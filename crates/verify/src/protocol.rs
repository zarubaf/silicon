// SPDX-License-Identifier: Apache-2.0
//! Minimal deterministic JSON-RPC protocol types and codec for `silicon-check serve`.

use std::collections::BTreeMap;
use std::fmt::Write;

/// Current JSON-RPC protocol version spoken with `silicon-check serve`.
pub const PROTOCOL_VERSION: u32 = 1;

/// Handshake response from `silicon-check serve`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct HandshakeResponse {
    pub protocol: u32,
    pub lean: String,
    pub capabilities: Vec<String>,
}

/// Request to verify a standalone Lean 4 obligation module.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct VerifyRequest {
    pub module: String,
    pub source: String,
    pub targets: Vec<String>,
}

/// Response from verifying a standalone Lean 4 obligation module.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct VerifyResponse {
    pub ok: bool,
    pub proved: bool,
    pub axioms: Vec<String>,
    pub error: Option<String>,
    pub line: Option<usize>,
    pub col: Option<usize>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
enum Json {
    Null,
    Bool(bool),
    Num(u64),
    Str(String),
    Arr(Vec<Json>),
    Obj(BTreeMap<String, Json>),
}

fn push_json_str(out: &mut String, s: &str) {
    out.push('"');
    for ch in s.chars() {
        match ch {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            c if (c as u32) < 0x20 => {
                let _ = write!(out, "\\u{:04x}", c as u32);
            }
            c => out.push(c),
        }
    }
    out.push('"');
}

/// Encodes a handshake request line as JSON.
#[must_use]
pub fn encode_handshake(id: u64) -> String {
    format!("{{\"id\":{id},\"method\":\"handshake\",\"protocol\":{PROTOCOL_VERSION}}}")
}

/// Encodes a verify request line as JSON.
#[must_use]
pub fn encode_verify(id: u64, req: &VerifyRequest) -> String {
    let mut out = String::new();
    let _ = write!(out, "{{\"id\":{id},\"method\":\"verify\",\"module\":");
    push_json_str(&mut out, &req.module);
    out.push_str(",\"source\":");
    push_json_str(&mut out, &req.source);
    out.push_str(",\"targets\":[");
    for (i, t) in req.targets.iter().enumerate() {
        if i > 0 {
            out.push(',');
        }
        push_json_str(&mut out, t);
    }
    out.push_str("]}");
    out
}

/// Encodes a shutdown request line as JSON.
#[must_use]
pub fn encode_shutdown(id: u64) -> String {
    format!("{{\"id\":{id},\"method\":\"shutdown\"}}")
}

/// Decodes a handshake response JSON line and verifies its response `id`.
///
/// # Errors
/// Returns an error message when JSON is malformed, required fields are missing, or `id` mismatches.
pub fn decode_handshake(line: &str, expected_id: u64) -> Result<HandshakeResponse, String> {
    let obj = parse_object(line)?;
    check_id(&obj, expected_id)?;
    let protocol = get_u64(&obj, "protocol")
        .and_then(|v| u32::try_from(v).ok())
        .ok_or_else(|| "handshake response missing integer `protocol`".to_owned())?;
    let lean = get_str(&obj, "lean")
        .ok_or_else(|| "handshake response missing string `lean`".to_owned())?;
    let capabilities = get_str_array(&obj, "capabilities").unwrap_or_default();
    Ok(HandshakeResponse {
        protocol,
        lean,
        capabilities,
    })
}

/// Decodes a verify response JSON line and verifies its response `id`.
///
/// # Errors
/// Returns an error message when JSON is malformed, required fields are missing, or `id` mismatches.
pub fn decode_verify(line: &str, expected_id: u64) -> Result<VerifyResponse, String> {
    let obj = parse_object(line)?;
    check_id(&obj, expected_id)?;
    let ok =
        get_bool(&obj, "ok").ok_or_else(|| "verify response missing boolean `ok`".to_owned())?;
    let proved = get_bool(&obj, "proved").unwrap_or(false);
    let axioms = get_str_array(&obj, "axioms").unwrap_or_default();
    let error = get_str(&obj, "error");
    let line_num = get_u64(&obj, "line").and_then(|v| usize::try_from(v).ok());
    let col = get_u64(&obj, "col").and_then(|v| usize::try_from(v).ok());
    Ok(VerifyResponse {
        ok,
        proved,
        axioms,
        error,
        line: line_num,
        col,
    })
}

fn check_id(obj: &BTreeMap<String, Json>, expected_id: u64) -> Result<(), String> {
    let got =
        get_u64(obj, "id").ok_or_else(|| "JSON-RPC response missing integer `id`".to_owned())?;
    if got != expected_id {
        return Err(format!(
            "JSON-RPC response id mismatch: expected {expected_id}, got {got}"
        ));
    }
    Ok(())
}

fn parse_object(input: &str) -> Result<BTreeMap<String, Json>, String> {
    let mut p = Parser {
        bytes: input.as_bytes(),
        pos: 0,
    };
    let val = p.value()?;
    p.ws();
    if p.pos != p.bytes.len() {
        return Err("trailing characters in JSON".to_owned());
    }
    match val {
        Json::Obj(map) => Ok(map),
        _ => Err("expected JSON object".to_owned()),
    }
}

fn get_bool(obj: &BTreeMap<String, Json>, key: &str) -> Option<bool> {
    match obj.get(key) {
        Some(Json::Bool(b)) => Some(*b),
        _ => None,
    }
}

fn get_u64(obj: &BTreeMap<String, Json>, key: &str) -> Option<u64> {
    match obj.get(key) {
        Some(Json::Num(n)) => Some(*n),
        _ => None,
    }
}

fn get_str(obj: &BTreeMap<String, Json>, key: &str) -> Option<String> {
    match obj.get(key) {
        Some(Json::Str(s)) => Some(s.clone()),
        _ => None,
    }
}

fn get_str_array(obj: &BTreeMap<String, Json>, key: &str) -> Option<Vec<String>> {
    match obj.get(key) {
        Some(Json::Arr(items)) => items
            .iter()
            .map(|item| match item {
                Json::Str(s) => Some(s.clone()),
                _ => None,
            })
            .collect(),
        _ => None,
    }
}

struct Parser<'a> {
    bytes: &'a [u8],
    pos: usize,
}

impl Parser<'_> {
    fn peek(&self) -> Option<u8> {
        self.bytes.get(self.pos).copied()
    }

    fn ws(&mut self) {
        while matches!(self.peek(), Some(b' ' | b'\t' | b'\r' | b'\n')) {
            self.pos += 1;
        }
    }

    fn expect(&mut self, expected: u8) -> Result<(), String> {
        if self.peek() == Some(expected) {
            self.pos += 1;
            Ok(())
        } else {
            Err(format!(
                "expected `{}` at byte {}",
                expected as char, self.pos
            ))
        }
    }

    fn literal(&mut self, lit: &[u8]) -> Result<(), String> {
        if self.bytes.get(self.pos..self.pos + lit.len()) == Some(lit) {
            self.pos += lit.len();
            Ok(())
        } else {
            Err(format!("invalid literal at byte {}", self.pos))
        }
    }

    fn value(&mut self) -> Result<Json, String> {
        self.ws();
        match self.peek() {
            Some(b'n') => {
                self.literal(b"null")?;
                Ok(Json::Null)
            }
            Some(b't') => {
                self.literal(b"true")?;
                Ok(Json::Bool(true))
            }
            Some(b'f') => {
                self.literal(b"false")?;
                Ok(Json::Bool(false))
            }
            Some(b'"') => self.string().map(Json::Str),
            Some(b'[') => self.array().map(Json::Arr),
            Some(b'{') => self.object().map(Json::Obj),
            Some(b'0'..=b'9') => self.number().map(Json::Num),
            _ => Err(format!("unexpected byte in JSON at {}", self.pos)),
        }
    }

    fn number(&mut self) -> Result<u64, String> {
        let start = self.pos;
        while matches!(self.peek(), Some(b'0'..=b'9')) {
            self.pos += 1;
        }
        let slice = std::str::from_utf8(&self.bytes[start..self.pos])
            .map_err(|_| "invalid number UTF-8".to_owned())?;
        slice
            .parse::<u64>()
            .map_err(|e| format!("invalid integer `{slice}`: {e}"))
    }

    fn hex4(&mut self) -> Result<u16, String> {
        let slice = self
            .bytes
            .get(self.pos..self.pos + 4)
            .ok_or_else(|| "truncated unicode escape".to_owned())?;
        let text = std::str::from_utf8(slice).map_err(|_| "invalid unicode escape".to_owned())?;
        self.pos += 4;
        u16::from_str_radix(text, 16).map_err(|_| format!("invalid hex escape `{text}`"))
    }

    fn string(&mut self) -> Result<String, String> {
        self.expect(b'"')?;
        let mut out = String::new();
        while let Some(b) = self.peek() {
            self.pos += 1;
            match b {
                b'"' => return Ok(out),
                b'\\' => {
                    let esc = self
                        .peek()
                        .ok_or_else(|| "truncated string escape".to_owned())?;
                    self.pos += 1;
                    match esc {
                        b'"' => out.push('"'),
                        b'\\' => out.push('\\'),
                        b'/' => out.push('/'),
                        b'n' => out.push('\n'),
                        b'r' => out.push('\r'),
                        b't' => out.push('\t'),
                        b'b' => out.push('\u{0008}'),
                        b'f' => out.push('\u{000c}'),
                        b'u' => {
                            let code = self.hex4()?;
                            if (0xD800..=0xDBFF).contains(&code) {
                                if self.bytes.get(self.pos..self.pos + 2) != Some(b"\\u") {
                                    return Err("unpaired UTF-16 high surrogate".to_owned());
                                }
                                self.pos += 2;
                                let low = self.hex4()?;
                                if !(0xDC00..=0xDFFF).contains(&low) {
                                    return Err("invalid UTF-16 low surrogate".to_owned());
                                }
                                let scalar = 0x10000
                                    + ((u32::from(code) - 0xD800) << 10)
                                    + (u32::from(low) - 0xDC00);
                                let ch = char::from_u32(scalar)
                                    .ok_or_else(|| "invalid unicode scalar value".to_owned())?;
                                out.push(ch);
                            } else if (0xDC00..=0xDFFF).contains(&code) {
                                return Err("unpaired UTF-16 low surrogate".to_owned());
                            } else {
                                let ch = char::from_u32(u32::from(code))
                                    .ok_or_else(|| "invalid unicode scalar value".to_owned())?;
                                out.push(ch);
                            }
                        }
                        _ => return Err(format!("invalid escape `\\{}`", esc as char)),
                    }
                }
                _ if b < 0x80 => out.push(b as char),
                _ => {
                    let start = self.pos - 1;
                    while let Some(nb) = self.peek() {
                        if nb == b'"' || nb == b'\\' || nb < 0x80 {
                            break;
                        }
                        self.pos += 1;
                    }
                    let s = std::str::from_utf8(&self.bytes[start..self.pos])
                        .map_err(|_| "invalid UTF-8 in JSON string".to_owned())?;
                    out.push_str(s);
                }
            }
        }
        Err("unterminated JSON string".to_owned())
    }

    fn array(&mut self) -> Result<Vec<Json>, String> {
        self.expect(b'[')?;
        let mut items = Vec::new();
        self.ws();
        if self.peek() == Some(b']') {
            self.pos += 1;
            return Ok(items);
        }
        loop {
            items.push(self.value()?);
            self.ws();
            match self.peek() {
                Some(b',') => self.pos += 1,
                Some(b']') => {
                    self.pos += 1;
                    return Ok(items);
                }
                _ => return Err(format!("expected `,` or `]` at byte {}", self.pos)),
            }
        }
    }

    fn object(&mut self) -> Result<BTreeMap<String, Json>, String> {
        self.expect(b'{')?;
        let mut map = BTreeMap::new();
        self.ws();
        if self.peek() == Some(b'}') {
            self.pos += 1;
            return Ok(map);
        }
        loop {
            self.ws();
            let key = self.string()?;
            self.ws();
            self.expect(b':')?;
            let val = self.value()?;
            map.insert(key, val);
            self.ws();
            match self.peek() {
                Some(b',') => self.pos += 1,
                Some(b'}') => {
                    self.pos += 1;
                    return Ok(map);
                }
                _ => return Err(format!("expected `,` or `}}` at byte {}", self.pos)),
            }
        }
    }
}
