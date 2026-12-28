// SPDX-License-Identifier: Apache-2.0
//! The lexer, the lossless syntax tree types, and the source position of the Silicon front end.

mod kind;
mod lexer;
mod number;
mod pos;

pub use kind::{SiliconLanguage, SyntaxKind, SyntaxNode, SyntaxToken};
pub use lexer::{LexError, Lexed, Token, is_identifier, lex};
pub use pos::Pos;

/// The names of the prelude types: the builtin types, then the prelude structs (design section
/// 5.6), as Lean `preludeTypeNames`. A message names a user struct or enum with one of these names
/// as `crate::X`. The tests of the resolver hold this list equal to its two tables.
pub const TYPE_NAMES: [&str; 21] = [
    "Bool",
    "UInt",
    "SInt",
    "Nat",
    "Int",
    "Unit",
    "Type",
    "String",
    "List",
    "Reg",
    "Wire",
    "Input",
    "Mem",
    "Instance",
    "Domain",
    "ReadResponse",
    "FieldInfo",
    "TypeInfo",
    "VariantInfo",
    "PortKey",
    "PortInfo",
];

#[cfg(test)]
mod tests {
    use super::*;
    use rowan::{GreenNodeBuilder, Language};

    #[test]
    fn tree_text_equals_input() {
        let input = "module M() { x := 1 >> 2; } /* open";
        let mut builder = GreenNodeBuilder::new();
        builder.start_node(SiliconLanguage::kind_to_raw(SyntaxKind::Root));
        for token in lex(input, 4096).tokens {
            builder.token(
                SiliconLanguage::kind_to_raw(token.kind),
                &input[token.range],
            );
        }
        builder.finish_node();
        let root = SyntaxNode::new_root(builder.finish());
        assert_eq!(root.kind(), SyntaxKind::Root);
        assert_eq!(root.text().to_string(), input);
    }
}
