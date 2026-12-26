// SPDX-License-Identifier: Apache-2.0
//! Runs an external program of the check, and ends each process that it
//! starts.

use std::os::unix::process::CommandExt as _;
use std::process::{Command, Output, Stdio};

use anyhow::Result;

/// Runs `command` in a process group of its own, waits for it, and then
/// kills each process of the group that is still alive. `sby` can return
/// while an engine process that it started still runs (#776), and no
/// process of a pair may outlive the pair. `sby` ends at its own time limit,
/// so this also covers a run that reaches the limit.
pub fn grouped(command: &mut Command) -> Result<Output> {
    let child = command
        .process_group(0)
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()?;
    // The leader of a new process group has the id of the group.
    let group = format!("-{}", child.id());
    let out = child.wait_with_output();
    // A group with no process left gives an error, which changes nothing.
    let _ = Command::new("kill").args(["-KILL", "--", &group]).output();
    Ok(out?)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn no_process_of_a_run_outlives_the_run() {
        // The sleeper has its own output, so the run does not wait for it.
        let mut command = Command::new("sh");
        command.args(["-c", "sleep 600 >/dev/null 2>&1 & echo $!"]);
        let out = grouped(&mut command).unwrap();
        let sleeper = String::from_utf8(out.stdout).unwrap();
        let stat = format!("/proc/{}/stat", sleeper.trim());
        // A killed process stays a zombie until its new parent reaps it.
        let gone = (0..100).any(|_| {
            let alive = std::fs::read_to_string(&stat).is_ok_and(|s| !s.contains(") Z "));
            if alive {
                std::thread::sleep(std::time::Duration::from_millis(50));
            }
            !alive
        });
        assert!(gone, "the sleeper of the run is alive");
    }
}
