// SPDX-License-Identifier: Apache-2.0
//! The one form of an assignment pattern that `firtool` writes and the
//! Verilog reader of Yosys rejects: a constant table as a packed array
//! (the design of the Chipyard equivalence, section 5).
//!
//! ```text
//! wire [3:0][2:0] t = '{3'h6, 3'h1, 3'h7, 3'h2};
//! ```
//!
//! [`concatenations`] writes such a pattern as a concatenation, which Yosys
//! reads. The two have the same value when the array is `[N-1:0][W-1:0]`,
//! the pattern has N elements, and each element is a literal `W'h...` whose
//! value fits in W bits. IEEE 1800-2017, section 10.9.1, gives the first
//! element of the pattern to the left bound N-1. Section 7.4.1 puts the
//! element N-1 of a packed array in the most significant W bits. A
//! concatenation puts its first operand there too (section 11.4.12), and
//! each literal has its own width W there, so no operand is extended or
//! cut. Each other pattern stays as it is, and Yosys rejects it.

use std::sync::LazyLock;

use regex::{Captures, Regex};

/// A wire of a packed array of two dimensions with an assignment pattern, at
/// the start of a line: the text before the pattern, the two left bounds, and
/// the elements.
static TABLE: LazyLock<Regex> = LazyLock::new(|| {
    Regex::new(r"(?m)(^[ \t]*wire \[(\d+):0\]\[(\d+):0\] [A-Za-z_][\w$]* =\s*)'\{([^}]*)\};")
        .unwrap_or_else(|e| unreachable!("{e}"))
});

/// Whether the literal `text` is `W'h...` with no `x` or `z`, and its value
/// fits in `width` bits.
fn literal(text: &str, width: usize) -> bool {
    let Some((size, digits)) = text.split_once("'h") else {
        return false;
    };
    let hex = !digits.is_empty() && digits.chars().all(|c| c.is_ascii_hexdigit());
    if size != width.to_string() || !hex {
        return false;
    }
    let digits = digits.trim_start_matches('0');
    let first = digits.chars().next().and_then(|c| c.to_digit(16));
    let bits = first.map_or(0, |d| {
        4 * (digits.len() - 1) + (32 - d.leading_zeros()) as usize
    });
    bits <= width
}

/// The text `text` with each constant table of `firtool` as a
/// concatenation.
pub fn concatenations(text: &str) -> String {
    let rewrite = |found: &Captures| {
        let count = found[2].parse::<usize>().ok().map(|n| n + 1);
        let width = found[3].parse::<usize>().ok().map(|w| w + 1);
        let elements: Vec<&str> = found[4].split(',').map(str::trim).collect();
        let plain = match (count, width) {
            (Some(count), Some(width)) => {
                elements.len() == count && elements.iter().all(|e| literal(e, width))
            }
            _ => false,
        };
        if plain {
            format!("{}{{{}}};", &found[1], &found[4])
        } else {
            found[0].to_owned()
        }
    };
    TABLE.replace_all(text, rewrite).into_owned()
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_constant_table_becomes_a_concatenation() {
        let table = "  wire [3:0][3:0] tab = '{4'h3, 4'hA, 4'h5, 4'h9};\n  assign y = tab[i];\n";
        assert_eq!(
            concatenations(table),
            "  wire [3:0][3:0] tab = {4'h3, 4'hA, 4'h5, 4'h9};\n  assign y = tab[i];\n"
        );
        let lines = "wire [1:0][63:0] rom =\n    '{64'h13579BDF02468ACE,\n      64'h2B};";
        assert_eq!(
            concatenations(lines),
            "wire [1:0][63:0] rom =\n    {64'h13579BDF02468ACE,\n      64'h2B};"
        );
        assert_eq!(
            concatenations("wire [0:0][31:0] one = '{32'h5A5};"),
            "wire [0:0][31:0] one = {32'h5A5};"
        );
    }

    #[test]
    fn each_other_pattern_stays() {
        for text in [
            // An element of another width: the pattern extends it, and a concatenation does not.
            "wire [1:0][3:0] t = '{3'h4, 4'h1};",
            // A value that does not fit in the width of its literal.
            "wire [1:0][2:0] t = '{3'hF, 3'h1};",
            // An element count that is not the size of the array.
            "wire [2:0][3:0] t = '{4'h4, 4'h1};",
            // A range that does not end at 0, an unknown bit, and no literal.
            "wire [1:0][4:1] t = '{4'h4, 4'h1};",
            "wire [1:0][3:0] t = '{4'hx, 4'h1};",
            "wire [1:0][3:0] t = '{a, 4'h1};",
            "wire [1:0][3:0] t = '{4'd4, 4'h1};",
            "wire [1:0][3:0] t = '{default: 4'h0};",
            // A type whose name ends in `wire` can have elements of another width.
            "my_wire [1:0][3:0] t = '{4'h4, 4'h1};",
            "my$wire [1:0][3:0] t = '{4'h4, 4'h1};",
            // An unpacked array: Yosys reads its pattern, and the `x` rule of the
            // side stops it (`table_unpacked`).
            "wire [3:0] t [1:0] = '{4'h4, 4'h1};",
        ] {
            assert_eq!(concatenations(text), text);
        }
    }
}
