// SPDX-License-Identifier: Apache-2.0
//! The `in=`, `ev=`, and `out=` vector lines of `run` (spec section 6.4.3).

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
    /// The event field names this word, and it is not a clock input of the top module.
    UnknownEdge(String),
    /// This clock input is not at its place in the port order of the event field.
    EdgeOutOfOrder(String),
    /// The event field names this clock input twice.
    EdgeTwice(String),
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
            VectorError::UnknownEdge(name) => {
                write!(f, "the top module has no clock input `{name}`")
            }
            VectorError::EdgeOutOfOrder(name) => {
                write!(f, "the clock `{name}` is out of port order in `ev=`")
            }
            VectorError::EdgeTwice(name) => write!(f, "the clock `{name}` is in `ev=` twice"),
        }
    }
}

impl std::error::Error for VectorError {}

fn is_blank(c: char) -> bool {
    c == ' ' || c == '\t'
}

fn split_tokens(text: &str) -> Vec<&str> {
    text.split(is_blank).filter(|t| !t.is_empty()).collect()
}

/// The tokens of the field `in=(...)` and of the optional event field `ev=(...)` of an input
/// line, without its LF. One or more spaces or tabs separate the two fields.
fn line_tokens(line: &str) -> Result<(Vec<&str>, Option<Vec<&str>>), String> {
    if line.contains(['\r', '\n']) {
        return Err("invalid input line ending".to_owned());
    }
    let (inputs, rest) = line
        .trim_matches(is_blank)
        .strip_prefix("in=(")
        .and_then(|body| body.split_once(')'))
        .ok_or_else(|| "expected in=(...)".to_owned())?;
    if rest.is_empty() {
        return Ok((split_tokens(inputs), None));
    }
    let field = rest.trim_start_matches(is_blank);
    if field.len() == rest.len() {
        return Err("expected a space before ev=(...)".to_owned());
    }
    let edges = field
        .strip_prefix("ev=(")
        .and_then(|names| names.strip_suffix(')'))
        .ok_or_else(|| "expected ev=(...)".to_owned())?;
    Ok((split_tokens(inputs), Some(split_tokens(edges))))
}

/// The name and value tokens of an input line `in=(...)` without an event field, without its
/// LF, and the names of its optional event field `ev=(...)`. Only spaces and tabs separate the
/// tokens. A front end with its own values reads its lines with it, and then reads the event
/// with [`event`], so a fault of the values comes first, as in [`parse_input`].
///
/// # Errors
/// Returns the message of the fault when the line has a CR or an LF, or lacks the form
/// `in=(...)`.
pub fn input_tokens(line: &str) -> Result<(Vec<&str>, Option<Vec<&str>>), String> {
    line_tokens(line)
}

/// The event of the names `edges` of an event field for the clocks of `top`. A line without the
/// field (`None`) has the full event.
///
/// # Errors
/// Returns the message of the fault when the names are not clocks of `top` in port order, each
/// at most once.
pub fn event(edges: Option<&[&str]>, top: &Module) -> Result<Event, String> {
    match edges {
        None => Ok(Event::full(top)),
        Some(names) => parse_edges(names, top).map_err(|e| e.to_string()),
    }
}

/// The event of the names in an event field: the clock inputs of `top` with an edge. They
/// come in port order, each at most once.
fn parse_edges(names: &[&str], top: &Module) -> Result<Event, VectorError> {
    let mut edges = vec![false; top.clocks.len()];
    // The first clock that the next name can take.
    let mut next = 0;
    for &name in names {
        let Some(clock) = top.clocks.iter().position(|c| c.name == name) else {
            return Err(VectorError::UnknownEdge(name.into()));
        };
        if clock < next {
            return Err(if edges[clock] {
                VectorError::EdgeTwice(name.into())
            } else {
                VectorError::EdgeOutOfOrder(name.into())
            });
        }
        edges[clock] = true;
        next = clock + 1;
    }
    Ok(Event(edges))
}

/// Reads one input line, without its LF, into the values of the data inputs
/// of `top`, in port order, and the event of the step. A line without the
/// field `ev=(...)` has the full event.
///
/// # Errors
/// Returns the first fault of the line.
pub fn parse_input(line: &str, top: &Module) -> Result<(Inputs, Event), VectorError> {
    let (tokens, edges) = line_tokens(line).map_err(|_| VectorError::Syntax)?;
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
    let event = match edges {
        None => Event::full(top),
        Some(names) => parse_edges(&names, top)?,
    };
    Ok((Inputs(values), event))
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
