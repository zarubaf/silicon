// SPDX-License-Identifier: Apache-2.0
//! The `in=` and `out=` vector lines of `run` (spec section 6.4.3).

use std::fmt;

use num_bigint::BigUint;

use crate::Bits;
use crate::interp::{Event, Inputs, Outputs};
use crate::typed::Module;

/// A fault in an input line. `run` reports it as a usage error, not as a
/// design error, so it has no error code.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum VectorError {
    /// The line does not match the tokenization of an input line.
    Syntax,
    /// The line lacks this input.
    Missing(String),
    /// The line lists this name after the last input.
    Extra(String),
    /// The top module has no data input with this name.
    Unknown(String),
    /// This input is not at its place in the port order.
    OutOfOrder(String),
    /// The value of this input does not fit its width.
    TooWide(String),
}

impl fmt::Display for VectorError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            VectorError::Syntax => write!(f, "the input line is not `in=(NAME VALUE ...)`"),
            VectorError::Missing(name) => write!(f, "the input `{name}` is missing"),
            VectorError::Extra(name) => write!(f, "`{name}` follows the last input"),
            VectorError::Unknown(name) => write!(f, "the top module has no input `{name}`"),
            VectorError::OutOfOrder(name) => write!(f, "the input `{name}` is out of port order"),
            VectorError::TooWide(name) => write!(f, "the value of `{name}` does not fit its width"),
        }
    }
}

impl std::error::Error for VectorError {}

fn is_blank(c: char) -> bool {
    c == ' ' || c == '\t'
}

/// The name and value tokens of an input line `in=(...)`, without its LF. Only spaces and
/// tabs separate the tokens. A front end with its own values reads its lines with it.
///
/// # Errors
/// Returns the message of the fault when the line has a CR or an LF, or lacks the form
/// `in=(...)`.
pub fn input_tokens(line: &str) -> Result<Vec<&str>, String> {
    if line.contains(['\r', '\n']) {
        return Err("invalid input line ending".to_owned());
    }
    let body = line
        .trim_matches(is_blank)
        .strip_prefix("in=(")
        .and_then(|rest| rest.strip_suffix(')'))
        .ok_or_else(|| "expected in=(...)".to_owned())?;
    Ok(body.split(is_blank).filter(|t| !t.is_empty()).collect())
}

/// Reads one input line, without its LF, into the values of the data inputs
/// of `top`, in port order, and the event of the step. A line has the full
/// event.
///
/// # Errors
/// Returns the first fault of the line.
pub fn parse_input(line: &str, top: &Module) -> Result<(Inputs, Event), VectorError> {
    let tokens = input_tokens(line).map_err(|_| VectorError::Syntax)?;
    let valid = |t: &str| {
        t.chars()
            .all(|c| c.is_ascii_alphanumeric() || "_$".contains(c))
    };
    let (pairs, odd) = tokens.as_chunks::<2>();
    if !odd.is_empty() || !tokens.iter().all(|t| valid(t)) {
        return Err(VectorError::Syntax);
    }
    let mut values = Vec::with_capacity(top.inputs.len());
    for (k, &[name, digits]) in pairs.iter().enumerate() {
        let Some(port) = top.inputs.get(k) else {
            return Err(VectorError::Extra(name.into()));
        };
        if name != port.name {
            return Err(if top.inputs.iter().any(|p| p.name == name) {
                VectorError::OutOfOrder(name.into())
            } else {
                VectorError::Unknown(name.into())
            });
        }
        if !digits.bytes().all(|b| b.is_ascii_digit()) {
            return Err(VectorError::Syntax);
        }
        let value = BigUint::parse_bytes(digits.as_bytes(), 10).ok_or(VectorError::Syntax)?;
        values.push(Bits::new(port.width.get(), value).ok_or(VectorError::TooWide(name.into()))?);
    }
    if let Some(port) = top.inputs.get(values.len()) {
        return Err(VectorError::Missing(port.name.clone()));
    }
    Ok((Inputs(values), Event::full(top)))
}

/// The inputs of `top` from one value for each data input, in port order. A front end with
/// its own vector format builds them with it. The result is `None` if the number or the
/// width of a value does not match the inputs.
#[must_use]
pub fn inputs(top: &Module, values: Vec<Bits>) -> Option<Inputs> {
    let fits = values.len() == top.inputs.len()
        && top
            .inputs
            .iter()
            .zip(&values)
            .all(|(port, value)| port.width.get() == value.width());
    fits.then_some(Inputs(values))
}

/// Prints the `out=` line of the outputs `values` of `top`, with its LF.
#[must_use]
pub fn print_output(top: &Module, values: &Outputs) -> String {
    output_line(
        top.outputs
            .iter()
            .zip(&values.0)
            .map(|(port, value)| (&port.name, value.to_biguint())),
    )
}

/// The `out=` line, with its LF, of the names and the printed values of the outputs, in port
/// order. A front end with its own values prints its lines with it.
#[must_use]
pub fn output_line<N: fmt::Display, V: fmt::Display>(
    values: impl IntoIterator<Item = (N, V)>,
) -> String {
    let pairs: Vec<String> = values
        .into_iter()
        .map(|(name, value)| format!("{name} {value}"))
        .collect();
    format!("out=({})\n", pairs.join(" "))
}
