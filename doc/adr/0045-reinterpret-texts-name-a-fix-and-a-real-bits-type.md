# 45. The texts of `reinterpret` name a fix and a bits type that exists

- Status: proposed
- Date: 2026-12-23

## Context

[ADR 0042](0042-reinterpret-gives-the-bits-of-each-hardware-data-type.md) fixes five `S010` texts of `reinterpret`. The review of slice 1 of ADR 0042 (pull request 730) found two faults. Three texts name no fix, but [ADR 0022](0022-normative-message-texts.md) makes each normative text end with its fix. A data type with 0 bits or with more than 65536 bits has no bits type, because `UInt[n]` needs `n` from 1 to 65536 (`S012`). The texts then name `UInt[0]` or, for example, `UInt[70000]`, and the fix "convert the value to UInt[0] first" is false.

## Decision

This table replaces the table of texts of ADR 0042. Each case keeps the code `S010`. The first row that applies gives the text. Each other part of ADR 0042 stays.

<!-- vale off -->

| Order | Case                                                               | Text                                                                                                                                                                 |
| ----- | ------------------------------------------------------------------ | -------------------------------------------------------------------------------------------------------------------------------------------------------------------- |
| 1     | `T` and `U` are each a `UInt` or an `SInt`, with different widths  | Unchanged: "`reinterpret` gives a type of the same width, so it does not convert {U} to {T}; change the width with `resize`"                                         |
| 2     | `T` or `U` is not hardware data                                    | "`reinterpret` converts only hardware data, not {X}; use hardware data, for example a `UInt`, on both sides"                                                         |
| 3     | `T` or `U` is a data type with 0 bits or with more than 65536 bits | New: "`reinterpret` has no bits type for {X}, because {X} has {k} bits, and a `UInt` has 1 to 65536 bits; convert its parts one at a time, or remove the conversion" |
| 4     | `T` and `U` are both data types                                    | Unchanged: "`reinterpret` converts {U} to {T} only through UInt[{m}]; convert the value to UInt[{m}] first"                                                          |
| 5     | `T` is a data type, and `U` is not `UInt[n]`                       | "`reinterpret` makes {T} only from UInt[{n}], not {U}; convert the value to UInt[{n}] first"                                                                         |
| 6     | `U` is a data type, and `T` is not `UInt[m]`                       | "`reinterpret` gives the bits of {U} only as UInt[{m}], not {T}; convert to UInt[{m}], then convert that value to {T}"                                               |

<!-- vale on -->

- `{T}` is the target type, and `{U}` is the type of the value. `{n}` is `data_bits(T)`, and `{m}` is `data_bits(U)`.
- In row 2, `{X}` is the first of `T` and `U` that is not hardware data. In row 3, `{X}` is the first of `T` and `U` that is such a data type, and `{k}` is its `data_bits`.
- Row 3 comes before rows 4 to 6. Thus the rows 4 to 6 always name a bits type that exists, and each fix of them is a valid step.
- Each fix is true in each case of its row. Row 6 names two steps, because `T` is a `UInt` or an `SInt` of another width or signedness.

## Consequences

- The texts of rows 2, 5, and 6 get their fix clauses now. Slices 2 and 3 of ADR 0042 thus implement the final texts once.
- The rule `spec-texts` needs no `fix` gap for these rows.
- The pins of slice 3 of ADR 0042 use these texts. `s010_reinterpret_enum_static_int` gets row 2, and `s010_reinterpret_enum_from_bool` gets row 4. New files pin rows 3, 5, and 6.
