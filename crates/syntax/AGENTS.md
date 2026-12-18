# Syntax

## Purpose

The `syntax` crate is the lexer and the lossless syntax tree of the Rust front end. It is layer 2 of the pipeline, after `core-ir`. See [the front end design](../../doc/design/2026-10-09-frontend.md), section 4.4.

## Owns

This crate owns the kinds of tokens and nodes, the `rowan` language of Silicon, the lexer, and the source position `Pos`. A position has a file index, a line, and a column, in this order. Thus the derived order is the position order of section 6.2 of the design. The root file has the index 0, and a position in a package file has the index of its file in the workspace. The lexer reports each lexical error as data with the code `S001` and a byte offset. It never prints. It takes the syntax depth, and the first bracket above that depth is an error token. The source generator is not in this crate. It is the crate `srcgen`. Later steps add the typed AST wrappers of the syntax tree and its source printer.

## Invariants

- The texts of the tokens, joined, equal the input for every string. Check: `cargo nextest run -p syntax`.
- The lexer does not panic on any input. An invalid character, an unterminated string, or an unterminated comment gives an error token. Check: `cargo nextest run -p syntax`.
- Operators use longest match, so `>>` is one token. Check: `cargo nextest run -p syntax`.
- Non-test code has no `unwrap`, no `expect`, and no panic on user input. Check: `just clippy`.

## Dependencies

This crate uses `rowan` for the tree. The tests use `proptest`. Its other users are later front-end crates and `srcgen`.

## How to test

Run `cargo nextest run -p syntax`, then `just check` from the repository root.
