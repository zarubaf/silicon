# Style

This guide gives the writing rules for prose and the formatter for each file type. [The foundation spec](../design/2026-10-08-repo-foundation.md), sections 5.1 and 8, is the source.

## Prose

All prose in Markdown follows ASD-STE100 Simplified Technical English (STE). The output style [`.claude/output-styles/ste.md`](../../.claude/output-styles/ste.md) holds the full rules. `.claude/settings.json` makes it the project default. Agents thus write in this style without a reminder.

Code, commands, quotations, and exact strings are exempt. Text that must stay verbatim goes between `<!-- vale off -->` and `<!-- vale on -->`.

Use the terms of [`CONTEXT.md`](../../CONTEXT.md) with their exact meaning. Do not use a synonym from an `_Avoid_` line.

## Mechanical rules

`just prose` runs `cargo xtask prose`. It regenerates the vale vocabulary from `CONTEXT.md`, then runs `vale` and `lychee` over the tracked Markdown. `vale` checks these STE rules:

| Rule | vale rule | Level |
| -- | -- | -- |
| At most 25 words per sentence | `Silicon.SentenceLength` | Error |
| No hedge stacking | `Silicon.HedgeStacking` | Error |
| No ellipsis | `Silicon.NoEllipsis` | Error |
| Glossary vocabulary | `Vale.Terms`, `Vale.Avoid` | Error |
| Active voice | `Silicon.Passive` | Warning |

`.vale.ini` sets `MinAlertLevel = warning`. Warnings show, but only errors fail the check. `Vale.Spelling` is off. `CONTEXT.md` is exempt from `Vale.Avoid`, because it names the rejected synonyms.

`lychee --offline` checks the internal links. A link to a missing file fails the check.

## Output-style rules

No check enforces these STE rules. They stay in the output style only:

- Use at most 3 nouns in a row.
- Put the main clause first.
- Use at most 20 words in an instruction.
- Write one instruction per sentence.
- Use simple tenses.
- Use an `-ing` word only as a noun or in a technical term.
- Use one term for one concept.
- Choose the plainest word.
- Define an uncommon term at its first use.
- Use at most 6 sentences in a paragraph.
- Use a vertical list for 3 or more items.

## Formatting

`just fmt` writes. `just check` verifies. The Nix flake pins every tool.

| Files | Tool | Configuration |
| -- | -- | -- |
| Rust | `rustfmt` | Stable options only |
| Markdown | `mdformat` with GFM, tables, and front-matter plugins | `wrap = "keep"`; tables without padding |
| Prose in Markdown | `vale` | Silicon STE style; vocabulary from `CONTEXT.md`; code blocks exempt |
| Lean | Lean style linters, warnings as errors; `xtask` whitespace and line-length check | Lean 4 has no standard formatter. Adopt one when it exists. |
| TOML | `taplo fmt` |  |
| Nix | `nixfmt` | RFC style |
| YAML | `yamlfmt` |  |
| `justfile` | `just --fmt` |  |
| All files | `.editorconfig` | LF, final newline, no trailing whitespace |

`mdformat` writes a table row as one line without alignment padding, and it keeps the line breaks of a paragraph (`wrap = "keep"`). The other value, `wrap = "no"`, joins the lines of a paragraph, so it does not permit one sentence on each source line. `just fmt-check` enforces the table form and the other rules of `mdformat`. It does not check where a line breaks.

Each group of files has its form:

| Files | Form | Check |
| -- | -- | -- |
| The five design documents of `DOCUMENTS` in `xtask/src/sentence_lines.rs` | One sentence on each source line of a paragraph and of a list item. Tables without padding. | `cargo xtask check` (rule `doc-sentence-lines`) for the lines. `just fmt-check` for the tables. |
| The ADRs in `doc/adr/` | One source line for each paragraph. Tables with padding. | `just fmt-check`. `doc/adr/.mdformat.toml` sets `wrap = "no"`, because the rule `adr-frozen` compares the lines of an accepted ADR. |
| The other Markdown files | One source line for each paragraph and for each list item. Tables without padding. | `just fmt-check` for the tables. The line form is a convention, because `mdformat` no longer joins lines. |

The rule `doc-sentence-lines` reads the prose of a listed document: each line outside a code block that is not a table row, a heading, or HTML. A changed word then shows as one changed sentence in a diff, not as a full paragraph. The rule fails a line in two cases:

- A sentence ends in the middle of the line. Text in a code span, in quotes, in parentheses, and in a link does not count.
- The line does not end with `.`, `?`, `!`, or `:`. A metadata item (`Status:`, `Date:`) and a list item that ends with `;` are exempt.

Indent a continuation line of a list item to the text of the item. `vale` reads a paragraph as one text, so a line break does not end a sentence, and `Silicon.SentenceLength` counts the same words.

Do not wrap a line of `AGENTS.md`, `CONTEXT.md`, or `doc/architecture.md`. Rules of `xtask` read these files line by line, and the guidance limits count lines.

A line break in a paragraph shows as a space. Thus write each line with a separate meaning as a list item. Write metadata, for example the status and the date, as a list with two items.

Generated output, for example emitted Verilog in `out/`, is not formatted and not committed. Snapshot files are compiler output. Tests compare them byte for byte.

## The site of the book

Zensical renders [the Silicon book](../book/README.md) as a site. The Nix flake pins it. Its configuration is [`doc/book/zensical.toml`](../book/zensical.toml).

| Recipe | Result |
| -- | -- |
| `just book` | Builds the site in `out/book/site/` in strict mode. `just ci` runs this recipe. |
| `just book-serve` | Serves the site for a preview. The address is `http://localhost:8000`. |

Both recipes run `cargo xtask book`. The command first writes a copy of the book to `out/book/docs/`. Zensical builds the site from the copy, because it cannot read these forms of the book:

- The opening fence of a `si` block names its file. In the copy, the fence names the lexer of Zig, and the file is the title of the block. Zensical has no lexer for Silicon, and the lexer of Zig gives near colors.
- The opening fence of a `lean` block names its file too. In the copy, the fence names the lexer of Lean 4, and the file is the title of the block.
- A link that leaves `doc/book/` has no target in the site. In the copy, the link goes to the file on the branch `main` of the repository.

Strict mode fails on a link to a page or to a heading that the book does not have. Zensical makes the navigation from the files of the book, so the navigation holds each chapter. A new chapter needs no entry in the configuration.

The command fails before the build in these cases:

- The rule `book-examples` rejects a fence of the chapter.
- A link that leaves the book has another form than `](../PATH)` or `](../PATH#HEADING)`. A title, a target between `<` and `>`, and a link definition are other forms.
- The target of a link that leaves the book does not exist.
- A link that leaves the book has a fragment, and its target is not a Markdown file.
- The fragment is not the anchor that GitHub gives to a heading of the target. The command reads only a heading that starts with `#` and has no markup outside a code span.
- An image is outside the book.
- A chapter has a `mermaid` block.

The command changes no text in a code block or in a code span.

The site makes no request to another server. The configuration loads no font, and the theme loads a script from another server only for a `mermaid` block. The build fails on such a block, so the site stays without a request.

The preview server shows the copy, not the book. After an edit, run `just book` in a second shell. The server then shows the new text.
