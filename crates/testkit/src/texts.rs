// SPDX-License-Identifier: Apache-2.0
//! The message texts of section 6.2 of the front-end spec. A row of a `Code | Case | Message`
//! table makes the text of its code normative: both front ends print it alike (section 11.4).

use std::collections::BTreeSet;
use std::path::Path;
use std::process::Output;
use std::sync::OnceLock;

use crate::report::parse_report;
use crate::suite::WORKSPACE;

/// The front-end spec, from the root of the workspace.
pub const SPEC: &str = "doc/design/2026-10-09-frontend.md";
/// The heading of section 6.2.
pub const SECTION: &str = "### 6.2 ";

/// A row of a message table of section 6.2.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Row {
    /// The line of the row in the spec, from 1.
    pub line: usize,
    pub code: String,
    pub case: String,
    pub text: String,
}

fn cells(line: &str) -> Vec<&str> {
    line.trim()
        .trim_matches('|')
        .split('|')
        .map(str::trim)
        .collect()
}

/// The header of a message table.
const HEADER: [&str; 3] = ["Code", "Case", "Message"];

/// The rows of each `Code | Case | Message` table in section 6.2 of `spec`. Section 6.2 also
/// has tables of another kind, for example the table of the passes. A header with a cell of
/// `HEADER` must be exactly `HEADER`, so a message table of another shape is an error, not a
/// table that the reader skips.
///
/// # Errors
///
/// Returns the reason when a header has a cell of `HEADER` but is not `HEADER`, when a row has
/// not 3 cells, or when section 6.2 has no message table.
pub fn rows(spec: &str) -> Result<Vec<Row>, String> {
    let mut rows = Vec::new();
    let mut in_section = false;
    let mut in_table = false;
    let mut after_row = false;
    for (i, line) in spec.lines().enumerate() {
        if line.starts_with("### ") || line.starts_with("## ") {
            in_section = line.starts_with(SECTION);
        }
        if !in_section || !line.starts_with('|') {
            in_table = false;
            after_row = false;
            continue;
        }
        let c = cells(line);
        if !after_row {
            after_row = true;
            in_table = c == HEADER;
            if !in_table && c.iter().any(|cell| HEADER.contains(cell)) {
                return Err(format!(
                    "{SPEC}:{}: a message table has the header `Code | Case | Message`",
                    i + 1
                ));
            }
        } else if in_table && !c[0].starts_with('-') {
            if c.len() != 3 {
                return Err(format!(
                    "{SPEC}:{}: a row of a message table has 3 cells",
                    i + 1
                ));
            }
            rows.push(Row {
                line: i + 1,
                code: c[0].trim_matches('`').to_owned(),
                case: c[1].to_owned(),
                text: c[2].to_owned(),
            });
        }
    }
    if rows.is_empty() {
        return Err(format!(
            "{SPEC} has no `Code | Case | Message` table in section 6.2"
        ));
    }
    Ok(rows)
}

/// The codes with a row in a message table of section 6.2 of `spec`.
///
/// # Errors
///
/// Returns the reason when `rows` fails.
pub fn codes(spec: &str) -> Result<BTreeSet<String>, String> {
    Ok(rows(spec)?.into_iter().map(|row| row.code).collect())
}

/// The codes with a row in section 6.2 of the spec of this workspace. The spec is read once.
pub(crate) fn normative() -> Result<&'static BTreeSet<String>, String> {
    static CODES: OnceLock<Result<BTreeSet<String>, String>> = OnceLock::new();
    CODES
        .get_or_init(|| {
            let path = Path::new(WORKSPACE).join(SPEC);
            let spec = std::fs::read_to_string(&path)
                .map_err(|e| format!("cannot read {}: {e}", path.display()))?;
            codes(&spec)
        })
        .as_ref()
        .map_err(Clone::clone)
}

/// `Ok` unless both front ends reject with a code of `codes` and print different reports. The
/// caller has made them agree on the code, the line, and the column.
///
/// # Errors
///
/// Returns both reports when they differ.
pub fn same_text(codes: &BTreeSet<String>, rust: &Output, lean: &Output) -> Result<(), String> {
    let (rust, lean) = (
        String::from_utf8_lossy(&rust.stdout),
        String::from_utf8_lossy(&lean.stdout),
    );
    match parse_report(&rust) {
        Some(report) if codes.contains(&report.code) && rust != lean => Err(format!(
            "the front ends print different texts for {}\nRust: {}\nLean: {}",
            report.code,
            rust.trim_end(),
            lean.trim_end()
        )),
        _ => Ok(()),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::os::unix::process::ExitStatusExt;

    const TABLE: &str = "\
## 6 Errors
| Code | Case | Message |
| `S001` | Outside | not a row |
### 6.2 Report order
| Code | Case | Message |
| ---- | ---- | ------- |
| `S021` | Uncovered | the text; add it |
| `S010` | Kind | another text; fix it |

| `S018` | After | not a row |
### 6.3 Next
| Code | Case | Message |
| `S004` | Later | not a row |
";

    #[test]
    fn rows_come_from_the_tables_of_section_6_2_only() {
        let rows = rows(TABLE).unwrap();
        let ids: Vec<(&str, &str)> = rows
            .iter()
            .map(|r| (r.code.as_str(), r.case.as_str()))
            .collect();
        assert_eq!(ids, [("S021", "Uncovered"), ("S010", "Kind")]);
        assert_eq!(
            (rows[0].line, rows[0].text.as_str()),
            (7, "the text; add it")
        );
        assert!(super::rows("### 6.2 x\n").is_err());
        let bad = TABLE.replace("| Kind |", "| Kind | x |");
        assert!(super::rows(&bad).unwrap_err().contains("3 cells"));
        assert_eq!(
            codes(TABLE).unwrap(),
            BTreeSet::from(["S010".to_owned(), "S021".to_owned()])
        );
    }

    #[test]
    fn another_table_is_skipped_and_a_message_table_of_another_shape_fails() {
        let heading = "### 6.2 Report order\n";
        let passes = "| Pass | Codes |\n| ---- | ----- |\n| 1 | `S001` |\n\n";
        let spec = TABLE.replace(heading, &format!("{heading}{passes}"));
        assert_eq!(super::rows(&spec).unwrap().len(), 2);
        assert_eq!(codes(&spec), codes(TABLE));
        let header = "| Code | Case | Message |\n| ----";
        for other in [
            "| Code | Message |",
            "| Code | Case | Text |",
            "| Case | Code | Message |",
        ] {
            let bad = TABLE.replace(header, &format!("{other}\n| ----"));
            let err = super::rows(&bad).unwrap_err();
            assert!(err.contains("has the header"), "{other}: {err}");
        }
    }

    #[test]
    fn the_spec_of_the_workspace_has_normative_codes() {
        let codes = normative().unwrap();
        assert!(
            codes.contains("S021") && !codes.contains("S015"),
            "{codes:?}"
        );
    }

    #[test]
    fn a_normative_code_needs_the_same_text() {
        let output = |stdout: &str| Output {
            status: std::process::ExitStatus::from_raw(1 << 8),
            stdout: stdout.as_bytes().to_vec(),
            stderr: Vec::new(),
        };
        let codes: BTreeSet<String> = ["S018".to_owned()].into();
        let rust = output("error[S018]: 3:4: `w` has a second binding; remove one\n");
        let lean = output("error[S018]: 3:4: `w` is bound twice; remove one\n");
        let error = same_text(&codes, &rust, &lean).unwrap_err();
        assert!(error.contains("S018") && error.contains("second binding"));
        assert!(error.contains("bound twice"));
        assert_eq!(same_text(&codes, &rust, &rust), Ok(()));
        let other = output("error[S015]: 3:4: out of fuel\n");
        let more = output("error[S015]: 3:4: no fuel\n");
        assert_eq!(same_text(&codes, &other, &more), Ok(()));
    }
}
