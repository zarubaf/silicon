// SPDX-License-Identifier: Apache-2.0
//! The error report `error[XNNN]: L:C: message` (spec 6.4.2). A position in a dependency file
//! prints the path of its file first: `error[XNNN]: FILE:L:C: message` (front-end spec 6.2).

/// The code and the position of a reported error. `file` is the path of a dependency file, or
/// `None` for the root file.
#[derive(Debug, PartialEq, Eq)]
pub struct Report {
    pub code: String,
    pub file: Option<String>,
    pub line: usize,
    pub col: usize,
}

/// The line and the column at the start of `s`, `L:C:`, and the text after them.
fn line_col(s: &str) -> Option<(usize, usize, &str)> {
    let (line, rest) = s.split_once(':')?;
    let (col, rest) = rest.split_once(':')?;
    Some((line.parse().ok()?, col.parse().ok()?, rest))
}

/// True when `s` is the path of a dependency file in a report: nonempty, without `:`, and
/// without whitespace. The report and the outcome check use this one rule.
pub(crate) fn is_report_file(s: &str) -> bool {
    !s.is_empty() && !s.contains(|c: char| c == ':' || c.is_whitespace())
}

/// Parses the report `error[XNNN]: L:C: message` or `error[XNNN]: FILE:L:C: message`. Returns
/// the report and the text after its position.
fn split_report(stdout: &str) -> Option<(Report, &str)> {
    let rest = stdout.strip_prefix("error[")?;
    let (code, rest) = rest.split_once("]: ")?;
    let (file, (line, col, rest)) = if let Some(found) = line_col(rest) {
        (None, found)
    } else {
        let (file, rest) = rest.split_once(':').filter(|(f, _)| is_report_file(f))?;
        (Some(file.to_owned()), line_col(rest)?)
    };
    let report = Report {
        code: code.to_owned(),
        file,
        line,
        col,
    };
    Some((report, rest))
}

/// Parses the report `error[XNNN]: L:C: message` or `error[XNNN]: FILE:L:C: message`.
#[must_use]
pub fn parse_report(stdout: &str) -> Option<Report> {
    split_report(stdout).map(|(report, _)| report)
}

/// The message of the first line of a report `error[XNNN]: L:C: message`.
#[must_use]
pub fn parse_message(stdout: &str) -> Option<&str> {
    let (_, rest) = split_report(stdout)?;
    rest.lines().next()?.strip_prefix(' ')
}

/// True when `stdout` holds exactly the `want` message in its first report line, or `want` is none.
#[must_use]
pub fn message_matches(stdout: &str, want: Option<&str>) -> bool {
    want.is_none_or(|text| parse_message(stdout) == Some(text))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_report_gives_code_line_and_column() {
        assert_eq!(
            parse_report("error[E004]: 3:7: x\n"),
            Some(Report {
                code: "E004".to_owned(),
                file: None,
                line: 3,
                col: 7
            })
        );
    }

    #[test]
    fn a_report_in_a_dependency_gives_its_file() {
        let text = "error[S003]: axi-1.8.0/lib.si:3:5: no `x`\n";
        assert_eq!(
            parse_report(text),
            Some(Report {
                code: "S003".to_owned(),
                file: Some("axi-1.8.0/lib.si".to_owned()),
                line: 3,
                col: 5
            })
        );
        assert_eq!(parse_message(text), Some("no `x`"));
    }

    #[test]
    fn the_message_is_the_rest_of_the_first_line() {
        assert_eq!(
            parse_message("error[S016]: 3:7: a: b\nmore\n"),
            Some("a: b")
        );
        assert_eq!(parse_message("ok\n"), None);
    }

    #[test]
    fn text_without_a_report_gives_none() {
        assert_eq!(parse_report("ok\n"), None);
        assert_eq!(parse_report("error[S001]: a:b:1: x\n"), None);
        assert_eq!(parse_report("error[S003]: a b.si:3:5: x\n"), None);
        assert_eq!(parse_report("error[S003]: :3:5: x\n"), None);
    }
}
