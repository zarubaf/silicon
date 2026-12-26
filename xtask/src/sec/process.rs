// SPDX-License-Identifier: Apache-2.0
//! Runs an external program of the check with a time limit. When the run
//! ends, each process that the program started ends too.
//!
//! A program can start a process that moves to a new process group or a new
//! session: `sby` starts each engine with `setpgrp`. A kill of a process group
//! or a session thus can miss a process. Each process of a run keeps the
//! environment of its parent, so a variable with a value for each run marks
//! each process of the run. After the run, a scan of `/proc` finds each
//! process with the mark, and each descendant of such a process, and kills
//! it (#817).

use std::os::unix::process::ExitStatusExt as _;
use std::process::{Child, Command, ExitStatus, Stdio};
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::mpsc::{self, Receiver, RecvTimeoutError};
use std::time::{Duration, Instant, SystemTime};

use anyhow::{Context, Result, bail};
use rustix::process::{Pid, Signal, kill_process};

/// The environment variable that marks each process of a run.
const MARK: &str = "SILICON_SEC_RUN";

/// The time from the stop signal to the kill, and the time that a pipe can
/// stay open after the kill.
const GRACE: Duration = Duration::from_secs(5);

/// The count of the runs of this process, for a mark of each run.
static RUNS: AtomicUsize = AtomicUsize::new(0);

/// How a run ended.
#[derive(Debug, PartialEq, Eq)]
pub enum End {
    /// The program exited with this code.
    Code(i32),
    /// A signal that the run did not send ended the program.
    Signal(i32),
    /// The program did not end in the time limit, and the run stopped it.
    Limit,
}

/// The end and the output of a run.
#[derive(Debug)]
pub struct Ended {
    pub end: End,
    pub stdout: String,
    pub stderr: String,
}

/// Runs `command` with no input and with the time limit `limit`, and
/// collects its output. At the limit, the program gets `SIGTERM`, and after
/// [`GRACE`] each process of the run gets `SIGKILL`. Also when the program
/// ends by itself, each process that it started and that is still alive gets
/// `SIGKILL`. A pipe of the output that stays open after this is an error.
pub fn run(command: &mut Command, limit: Duration) -> Result<Ended> {
    let program = command.get_program().to_string_lossy().into_owned();
    // The id of this process, the time, and a count make a value that no
    // other run on the host has.
    let index = RUNS.fetch_add(1, Ordering::Relaxed);
    let time = SystemTime::now()
        .duration_since(SystemTime::UNIX_EPOCH)
        .unwrap_or_default();
    let mark = format!("{}.{}.{index}", std::process::id(), time.as_nanos());
    let mut child = command
        .env(MARK, &mark)
        .stdin(Stdio::null())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .with_context(|| format!("cannot run `{program}`"))?;
    let mut pipes = Pipes::new(&mut child);
    let end = if let Some(status) = wait(&mut child, &mut pipes, Instant::now() + limit)? {
        match status.code() {
            Some(code) => End::Code(code),
            None => End::Signal(status.signal().unwrap_or_default()),
        }
    } else {
        stop(&child, Signal::TERM);
        wait(&mut child, &mut pipes, Instant::now() + GRACE)?;
        End::Limit
    };
    // The sweep also kills the program itself when it is alive after the grace time.
    let left = sweep(&format!("{MARK}={mark}"));
    // The program is a child of this process, so its id stays its own until
    // the wait. A program that already ended gets no signal.
    let _ = child.kill();
    if wait(&mut child, &mut pipes, Instant::now() + GRACE)?.is_none() {
        bail!("`{program}` does not end after `SIGKILL`");
    }
    if !left.is_empty() {
        bail!("the processes {left:?} of `{program}` do not end");
    }
    let [stdout, stderr] = pipes.collect().with_context(|| format!("`{program}`"))?;
    Ok(Ended {
        end,
        stdout,
        stderr,
    })
}

/// The output pipes of a run. A thread reads each pipe to its end, so a pipe
/// that a process holds open blocks no wait of the run. Each thread sends
/// its pipe and its bytes when the pipe closes.
struct Pipes {
    closed: Receiver<(usize, std::io::Result<Vec<u8>>)>,
    bytes: [Option<std::io::Result<Vec<u8>>>; 2],
}

impl Pipes {
    fn new(child: &mut Child) -> Self {
        let (send, closed) = mpsc::channel();
        let read = |index: usize, pipe: Option<Box<dyn std::io::Read + Send>>| {
            let send = send.clone();
            std::thread::spawn(move || {
                let mut bytes = Vec::new();
                let read = pipe.map_or(Ok(0), |mut p| p.read_to_end(&mut bytes));
                let _ = send.send((index, read.map(|_| bytes)));
            });
        };
        read(0, child.stdout.take().map(|p| Box::new(p) as _));
        read(1, child.stderr.take().map(|p| Box::new(p) as _));
        Self {
            closed,
            bytes: [None, None],
        }
    }

    /// Whether each pipe closed.
    fn done(&self) -> bool {
        self.bytes.iter().all(Option::is_some)
    }

    /// Waits up to `pause` for a pipe to close.
    fn next(&mut self, pause: Duration) {
        match self.closed.recv_timeout(pause) {
            Ok((index, bytes)) => self.bytes[index] = Some(bytes),
            // A reader that ended with no message leaves no pipe to wait for.
            Err(RecvTimeoutError::Disconnected) => std::thread::sleep(pause),
            Err(RecvTimeoutError::Timeout) => {}
        }
    }

    /// The text of stdout and of stderr. A pipe that stays open [`GRACE`]
    /// after the sweep is an error.
    fn collect(mut self) -> Result<[String; 2]> {
        let deadline = Instant::now() + GRACE;
        while !self.done() && Instant::now() < deadline {
            self.next(deadline.saturating_duration_since(Instant::now()));
        }
        let [stdout, stderr] = self.bytes;
        let text = |bytes: Option<std::io::Result<Vec<u8>>>, name: &str| -> Result<String> {
            let bytes = bytes
                .with_context(|| format!("the {name} stays open after the end"))?
                .with_context(|| format!("cannot read the {name}"))?;
            Ok(String::from_utf8_lossy(&bytes).into_owned())
        };
        Ok([text(stdout, "stdout")?, text(stderr, "stderr")?])
    }
}

/// Waits for `child` until `deadline`. Returns its exit status, or `None`
/// at the deadline. A program closes its pipes when it ends, so the wait
/// wakes when a pipe closes. When the pipes are closed or a process holds
/// them open, it checks the program at growing intervals.
fn wait(child: &mut Child, pipes: &mut Pipes, deadline: Instant) -> Result<Option<ExitStatus>> {
    let mut pause = Duration::from_millis(1);
    loop {
        if let Some(status) = child.try_wait()? {
            return Ok(Some(status));
        }
        let now = Instant::now();
        if now >= deadline {
            return Ok(None);
        }
        if pipes.done() {
            std::thread::sleep(pause.min(deadline - now));
            pause = (pause * 2).min(Duration::from_millis(50));
        } else {
            pipes.next(Duration::from_millis(50).min(deadline - now));
        }
    }
}

/// Sends `signal` to `child`. A process that already ended gives an error,
/// which changes nothing.
fn stop(child: &Child, signal: Signal) {
    if let Some(pid) = i32::try_from(child.id()).ok().and_then(Pid::from_raw) {
        let _ = kill_process(pid, signal);
    }
}

/// Kills each process of the run of `mark` ([`snapshot`]), round by round,
/// until a snapshot has no member. Returns the processes that are still
/// alive after many rounds. Each kill reaches only a process that the
/// program of the run started: a process inherits the mark of a run only
/// from the program, the value of the mark is new for each run, and a
/// descendant counts only through a parent that is a member.
///
/// A round takes its snapshot before its first kill, and it kills the
/// deepest members first, so no parent dies before its children get the
/// signal. Just before each kill, the process must still have the start time
/// of the snapshot, and so must the parent that made it a member, unless
/// that parent ended. Thus an id that a new process took after the snapshot
/// gets no signal. The window that stays is the few microseconds between the
/// last read of `stat` and the kill. A child that clears its environment and
/// whose parent ends by itself before the snapshot is no member.
fn sweep(mark: &str) -> Vec<u32> {
    let mut left = Vec::new();
    for _ in 0..100 {
        let mut members = snapshot(mark);
        left = members.iter().map(|m| m.pid).collect();
        if members.is_empty() {
            break;
        }
        members.sort_by_key(|m| std::cmp::Reverse(m.depth));
        for member in &members {
            let same = |pid: u32, start: u64| stat(pid).is_some_and(|s| s.start == start);
            // A zombie keeps its start time, so a parent that ended passes too.
            let parent = member
                .parent
                .is_none_or(|(pid, start)| stat(pid).is_none_or(|s| s.start == start));
            if !(same(member.pid, member.start) && parent) {
                continue;
            }
            if let Some(pid) = i32::try_from(member.pid).ok().and_then(Pid::from_raw) {
                let _ = kill_process(pid, Signal::KILL);
            }
        }
        std::thread::sleep(Duration::from_millis(10));
    }
    left
}

/// A member of a run in one snapshot of `/proc`.
struct Member {
    pid: u32,
    /// The start time, which tells this process from a later one with its id.
    start: u64,
    /// The parent and its start time, for a member that has no mark itself.
    parent: Option<(u32, u64)>,
    /// The count of members above it.
    depth: usize,
}

/// The ids of the processes of the run of `mark` in one snapshot.
#[cfg(test)]
pub fn members(mark: &str) -> Vec<u32> {
    snapshot(mark).iter().map(|m| m.pid).collect()
}

/// The processes that are alive and that carry `mark` (`NAME=value`) in
/// their environment, or descend from such a process, in one read of
/// `/proc`. A process that clears its environment thus stays a member while
/// its parent lives. A zombie does not count: it is dead, and its parent or
/// `init` reaps it. A process whose environment this user cannot read is no
/// member.
fn snapshot(mark: &str) -> Vec<Member> {
    let Ok(entries) = std::fs::read_dir("/proc") else {
        return Vec::new();
    };
    // Each live process, with its state and whether it carries the mark.
    let mut live = Vec::new();
    for pid in entries
        .flatten()
        .filter_map(|e| e.file_name().to_str()?.parse::<u32>().ok())
    {
        let Ok(environ) = std::fs::read(format!("/proc/{pid}/environ")) else {
            continue;
        };
        let Some(stat) = stat(pid).filter(|s| !s.dead()) else {
            continue;
        };
        let marked = environ.split(|b| *b == 0).any(|v| v == mark.as_bytes());
        live.push((pid, stat, marked));
    }
    let mut found: Vec<Member> = live
        .iter()
        .filter(|p| p.2)
        .map(|p| Member {
            pid: p.0,
            start: p.1.start,
            parent: None,
            depth: 0,
        })
        .collect();
    // A descendant can come after its ancestor in the list, so repeat.
    loop {
        let more: Vec<Member> = live
            .iter()
            .filter(|p| found.iter().all(|m| m.pid != p.0))
            .filter_map(|p| {
                let parent = found.iter().find(|m| m.pid == p.1.parent)?;
                Some(Member {
                    pid: p.0,
                    start: p.1.start,
                    parent: Some((parent.pid, parent.start)),
                    depth: parent.depth + 1,
                })
            })
            .collect();
        if more.is_empty() {
            return found;
        }
        found.extend(more);
    }
}

/// The fields of `/proc/<pid>/stat` that the sweep reads.
struct Stat {
    state: char,
    parent: u32,
    /// The start time after the boot, in clock ticks (field 22).
    start: u64,
}

impl Stat {
    /// Whether the process ended: a zombie, or a process that its parent reaps.
    fn dead(&self) -> bool {
        self.state == 'Z' || self.state == 'X'
    }
}

/// The state, the parent, and the start time of the process `pid`. The
/// name of the program, in parentheses, can hold each byte, so the fields
/// after it start at the last `)`: field 3 (the state) is the first one.
fn stat(pid: u32) -> Option<Stat> {
    let text = std::fs::read_to_string(format!("/proc/{pid}/stat")).ok()?;
    let fields: Vec<&str> = text
        .get(text.rfind(')')? + 1..)?
        .split_whitespace()
        .collect();
    Some(Stat {
        state: fields.first()?.chars().next()?,
        parent: fields.get(1)?.parse().ok()?,
        start: fields.get(22 - 3)?.parse().ok()?,
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    /// The command `python3 -c code`, with the mark `SEC_TEST` of the test `name`.
    /// Returns the command and the mark.
    fn stub(code: &str, name: &str) -> (Command, String) {
        let value = format!("{}.{name}", std::process::id());
        let mut command = Command::new("python3");
        command.args(["-c", code]).env("SEC_TEST", &value);
        (command, format!("SEC_TEST={value}"))
    }

    /// Whether the process `pid` ended. A killed process stays a zombie until
    /// its new parent reaps it.
    fn gone(pid: &str) -> bool {
        let stat = format!("/proc/{}/stat", pid.trim());
        (0..100).any(|_| {
            let alive = std::fs::read_to_string(&stat).is_ok_and(|s| !s.contains(") Z "));
            if alive {
                std::thread::sleep(Duration::from_millis(50));
            }
            !alive
        })
    }

    /// A program that starts a child and exits. The child runs `how`,
    /// starts a grandchild, and exits. The grandchild sends its id to the
    /// program and sleeps, with the stdout of the program open.
    fn orphan(how: &str) -> String {
        format!(
            "import os, time\nr, w = os.pipe()\nif os.fork() == 0:\n    {how}\n    \
             if os.fork() == 0:\n        os.write(w, b'%d\\n' % os.getpid())\n        \
             time.sleep(600)\n    os._exit(0)\nprint(os.read(r, 32).decode().strip(), flush=True)\n"
        )
    }

    #[test]
    fn no_process_of_a_run_outlives_the_run() {
        // The sleeper has its own output, so the run does not wait for it.
        let mut command = Command::new("sh");
        command.args(["-c", "sleep 600 >/dev/null 2>&1 & echo $!"]);
        let out = run(&mut command, Duration::from_secs(60)).unwrap();
        assert!(gone(&out.stdout), "the sleeper of the run is alive");
    }

    #[test]
    fn a_process_in_a_new_group_or_session_ends_with_the_run() {
        for (how, name) in [
            ("pass", "same"),
            ("os.setpgrp()", "group"),
            ("os.setsid()", "session"),
        ] {
            let (mut command, mark) = stub(&orphan(how), name);
            let start = Instant::now();
            let out = run(&mut command, Duration::from_secs(60)).unwrap();
            // The grandchild holds the stdout open, and the run does not wait for it.
            assert!(start.elapsed() < Duration::from_secs(30), "{name}");
            assert_eq!(out.end, End::Code(0), "{name}");
            assert!(gone(&out.stdout), "{name}: the grandchild is alive");
            assert_eq!(members(&mark), Vec::<u32>::new(), "{name}");
        }
    }

    #[test]
    fn a_process_outside_the_run_stays_alive() {
        // A sibling of the program in the session and the process group of the test.
        let mut sibling = Command::new("sleep").arg("600").spawn().unwrap();
        let (mut command, mark) = stub(&orphan("os.setpgrp()"), "sibling");
        let out = run(&mut command, Duration::from_secs(60)).unwrap();
        assert!(gone(&out.stdout), "the grandchild is alive");
        assert_eq!(members(&mark), Vec::<u32>::new());
        let alive = sibling.try_wait().unwrap().is_none();
        sibling.kill().unwrap();
        sibling.wait().unwrap();
        assert!(alive, "the run killed a process that it did not start");
    }

    #[test]
    fn a_program_at_its_time_limit_ends_with_each_process() {
        // The program ignores the stop signal, and its child clears its environment.
        let code = "import signal, subprocess, sys, time\n\
            signal.signal(signal.SIGTERM, signal.SIG_IGN)\n\
            p = subprocess.Popen([sys.executable, '-c', 'import time; time.sleep(600)'], env={})\n\
            print(p.pid, flush=True)\ntime.sleep(600)\n";
        let (mut command, mark) = stub(code, "limit");
        let start = Instant::now();
        let out = run(&mut command, Duration::from_secs(1)).unwrap();
        assert_eq!(out.end, End::Limit);
        assert!(start.elapsed() < GRACE + Duration::from_secs(10));
        assert!(gone(&out.stdout), "the child is alive");
        assert_eq!(members(&mark), Vec::<u32>::new());
    }

    #[test]
    fn each_child_with_a_cleared_environment_ends_with_its_parent() {
        // The program ignores the stop signal, so it lives until the sweep.
        let code = "import shutil, signal, subprocess, time\n\
            signal.signal(signal.SIGTERM, signal.SIG_IGN)\n\
            sleep = shutil.which('sleep')\n\
            children = [subprocess.Popen([sleep, '60'], env={}) for _ in range(200)]\n\
            print(' '.join(str(c.pid) for c in children), flush=True)\ntime.sleep(60)\n";
        let (mut command, mark) = stub(code, "children");
        let out = run(&mut command, Duration::from_secs(10)).unwrap();
        assert_eq!(out.end, End::Limit);
        let children: Vec<&str> = out.stdout.split_whitespace().collect();
        assert_eq!(children.len(), 200);
        let escaped: Vec<&&str> = children.iter().filter(|c| !gone(c)).collect();
        assert!(escaped.is_empty(), "{} children escaped", escaped.len());
        assert_eq!(members(&mark), Vec::<u32>::new());
    }

    #[test]
    fn the_end_of_a_program_gives_its_code_or_its_signal() {
        let (mut command, _) = stub("import sys; print('out'); sys.exit(3)", "code");
        let out = run(&mut command, Duration::from_secs(60)).unwrap();
        assert_eq!((out.end, out.stdout.as_str()), (End::Code(3), "out\n"));
        let (mut command, _) = stub("import os; os.kill(os.getpid(), 9)", "signal");
        let out = run(&mut command, Duration::from_secs(60)).unwrap();
        assert_eq!(out.end, End::Signal(9));
    }
}
