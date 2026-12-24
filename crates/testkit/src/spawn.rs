// SPDX-License-Identifier: Apache-2.0
//! Runs a command with a given standard input.

use std::io::Write;
use std::process::{Command, Output, Stdio};

/// Runs `command` with `stdin` as input and collects its output.
///
/// # Errors
///
/// Returns an error when the command cannot start or its output cannot be read.
pub fn spawn(command: &mut Command, stdin: &str) -> std::io::Result<Output> {
    let mut child = command
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .map_err(|e| {
            let program = command.get_program().to_string_lossy().into_owned();
            std::io::Error::new(e.kind(), format!("cannot run `{program}`: {e}"))
        })?;
    let pipe = child.stdin.take();
    // A thread writes the input while this thread reads the output. A command that writes each
    // output line before it reads the next input line fills the output pipe, so a write before
    // the read can block both processes forever (#759).
    let (written, output) = std::thread::scope(|scope| {
        let writer =
            scope.spawn(move || pipe.map_or(Ok(()), |mut p| p.write_all(stdin.as_bytes())));
        let output = child.wait_with_output();
        (writer.join(), output)
    });
    let output = output?;
    match written.map_err(|_| std::io::Error::other("the input writer panicked"))? {
        // A command that fails before it reads stdin closes the pipe.
        Err(e) if e.kind() != std::io::ErrorKind::BrokenPipe => Err(e),
        _ => Ok(output),
    }
}

