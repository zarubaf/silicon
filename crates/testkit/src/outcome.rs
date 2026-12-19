// SPDX-License-Identifier: Apache-2.0
//! The result of one command that the two front ends must share.

use crate::report::is_report_file;
use std::process::Output;

/// What a front end printed for one file: the full dump on success, as bytes (exit 0), or the prefix
/// `error[S0xx]: LINE:COL:` of its diagnostic (exit 1). A position in a dependency file has the
/// prefix `error[S0xx]: FILE:LINE:COL:`, so the file compares too (front-end spec 6.2).
#[derive(Debug, PartialEq, Eq)]
pub struct Outcome {
    pub code: i32,
    pub report: Vec<u8>,
}

/// Splits a nonempty run of digits off the front of `s`.
fn number(s: &str) -> Option<(&str, &str)> {
    let n = s.bytes().take_while(u8::is_ascii_digit).count();
    (n > 0).then(|| s.split_at(n))
}

/// The text after `LINE:COL:` at the start of `s`.
fn after_line_col(s: &str) -> Option<&str> {
    let (_, rest) = number(s)?;
    let (_, rest) = number(rest.strip_prefix(':')?)?;
    rest.strip_prefix(':')
}

/// The prefix `error[S0xx]: LINE:COL:` or `error[S0xx]: FILE:LINE:COL:` of the first line of
/// `stdout`. A file follows the rule of `is_report_file`.
fn diagnostic_prefix(stdout: &str) -> Option<&str> {
    // A source code `Sxxx`, or a code `Cxxx` of the checker of slice 6a.
    let rest = stdout
        .strip_prefix("error[S")
        .or_else(|| stdout.strip_prefix("error[C"))?;
    let (digits, rest) = rest.split_at_checked(3)?;
    if !digits.bytes().all(|b| b.is_ascii_digit()) {
        return None;
    }
    let rest = rest.strip_prefix("]: ")?;
    let rest = after_line_col(rest).or_else(|| {
        let (_, rest) = rest.split_once(':').filter(|(f, _)| is_report_file(f))?;
        after_line_col(rest)
    })?;
    Some(&stdout[..stdout.len() - rest.len()])
}

/// The outcome of a command, or why the command did not behave like a source command. Only exit 0 and
/// exit 1 with a valid diagnostic count. A signal and every other exit code fail.
///
/// # Errors
///
/// Returns the reason, with the status and both streams, when the command is not a valid run.
pub fn classify(out: &Output) -> Result<Outcome, String> {
    let stdout = String::from_utf8_lossy(&out.stdout);
    let fail = |why: &str| {
        Err(format!(
            "{why}\nstatus: {}\nstdout: {stdout}\nstderr: {}",
            out.status,
            String::from_utf8_lossy(&out.stderr)
        ))
    };
    match out.status.code() {
        Some(0) => Ok(Outcome {
            code: 0,
            report: out.stdout.clone(),
        }),
        Some(1) => match diagnostic_prefix(&stdout) {
            Some(prefix) => Ok(Outcome {
                code: 1,
                report: prefix.as_bytes().to_vec(),
            }),
            None => fail("exit 1 without a diagnostic `error[S0xx]: LINE:COL:`"),
        },
        Some(_) => fail("neither exit 0 nor exit 1"),
        None => fail("the command ended without an exit code (a signal)"),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::os::unix::process::ExitStatusExt;
    use std::process::ExitStatus;

    fn output(status: i32, stdout: &str) -> Output {
        Output {
            status: ExitStatus::from_raw(status),
            stdout: stdout.as_bytes().to_vec(),
            stderr: b"boom".to_vec(),
        }
    }

    fn exited(code: i32, stdout: &str) -> Output {
        output(code << 8, stdout)
    }

    #[test]
    fn exit_0_keeps_the_full_dump() {
        let out = classify(&exited(0, "(const a)\n"));
        assert_eq!(
            out,
            Ok(Outcome {
                code: 0,
                report: b"(const a)\n".to_vec()
            })
        );
    }

    #[test]
    fn exit_1_keeps_the_prefix_without_the_message() {
        let out = classify(&exited(1, "error[S001]: 12:5: any text\n"));
        assert_eq!(
            out,
            Ok(Outcome {
                code: 1,
                report: b"error[S001]: 12:5:".to_vec()
            })
        );
    }

    #[test]
    fn exit_1_takes_a_code_of_the_checker() {
        let out = classify(&exited(1, "error[C002]: 11:1: any text\n"));
        assert_eq!(out.map(|o| o.code), Ok(1));
        assert!(classify(&exited(1, "error[E002]: 11:1: any text\n")).is_err());
    }

    #[test]
    fn exit_1_keeps_the_file_of_a_dependency() {
        let out = classify(&exited(1, "error[S003]: axi-1.8.0/lib.si:3:5: x\n"));
        assert_eq!(
            out,
            Ok(Outcome {
                code: 1,
                report: b"error[S003]: axi-1.8.0/lib.si:3:5:".to_vec()
            })
        );
    }

    #[test]
    fn exit_2_fails_and_reports_stderr() {
        let err = classify(&exited(2, "")).unwrap_err();
        assert!(
            err.contains("neither exit 0 nor exit 1") && err.contains("boom"),
            "{err}"
        );
    }

    #[test]
    fn a_signal_fails() {
        assert!(classify(&output(11, "")).unwrap_err().contains("signal"));
    }

    #[test]
    fn exit_1_without_a_diagnostic_fails() {
        for stdout in [
            "",
            "oops\n",
            "error[E001]: 1:1: x\n",
            "error[S01]: 1:1: x\n",
            "error[S001]: 1: x\n",
            "error[S001]: a:1: x\n",
            "error[S001]: a b:1:1: x\n",
            "error[S001]: :1:1: x\n",
        ] {
            assert!(classify(&exited(1, stdout)).is_err(), "{stdout:?}");
        }
    }

    #[test]
    fn exit_0_compares_bytes_that_are_no_utf8() {
        let mut out = exited(0, "");
        out.stdout = vec![0xff, 0xfe];
        assert_eq!(classify(&out).unwrap().report, [0xff, 0xfe]);
    }
}
