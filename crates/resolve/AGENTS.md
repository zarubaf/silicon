# Resolve

## Purpose

The `resolve` crate is the name resolver of the Rust front end. It is layer 4 of the pipeline, after `parse`. See [the front end design](../../doc/design/2026-10-09-frontend.md), sections 4.1 and 6.

## Owns

This crate owns the item table, the scopes, the prelude, and the resolved AST. It resolves all files of a workspace (design section 9.7) into one item array. The array holds the root, then each package in index order, then the prelude structs. Each file has its own item scope, and pass 2 runs over all files before pass 3. A resolved AST owns the items and the syntax depth of its parse. It does not own the `Parse`. It also owns a map from the node id of each name node to its target. The parser gives the ids. It also maps the node id of each call and each receiver call to its call site. It also records the parameter that the receiver of a receiver call binds to. Two nodes can have the same position, so the maps do not use positions. A target is an index of a declaration, or a prelude name. It has no reference cycle. Errors are data: each has a code, a line, and a column, and the resolver never prints. One walk finds `S002` and `S003`. A family pre-pass runs before the statements of a module body and of a `fn` body without `comptime`. It visits each statement at each block depth, but no nested item. It binds one family for each indexed port name in the scope of the body, so the family is visible in the whole body. A module body cannot select a family that only a helper declares: the name is `S003`. A port with an `as` key is no port name of the pre-pass. Each indexed declaration then takes that binding and declares its name again in its own block. This rebinding finds a clash with a `let` of the same block. The walk reports the `S002` errors if there are any, and else the `S003` errors. Scope lookup uses one `BTreeMap` for each namespace, so a lookup does not depend on the nesting. `resolve_expr` resolves one expression in the file scope, such as the `EXPR` of `eval`, and ranks the errors the same way. It is a different parse, so it has its own map of targets. It keeps the syntax depth of its own parse.

The module `prelude` owns the prelude names. It also owns the parameter modes of each prelude function, from the table in section 5.6 of the design. `typeck` and `elab` read the recorded receiver parameter, and `typeck` reads the modes for the static positions.

## Invariants

- A name is unique in its scope. A scope is the file, the parameters with the top statements of a body, or a block. A declaration can shadow an outer name and a prelude name. Check: `cargo nextest run -p resolve`.

- The position of `S002` is the name in the later declaration. Check: `cargo nextest run -p resolve`.

- Each name resolves. A type name is a prelude type, a `struct` item, a `type` item, an `enum` item, or a local, such as a `type` statement or a parameter of type `Type`. `elab` rejects a local that holds no type. The module of an `instance` is a module item, and a name in an expression is not a module, but the first argument of `Instance`. A local is in scope after its statement. A module without a `domains` clause has the domain `clock`. No name node declares it, so `Resolved::implicit_domain` gives its declaration. Items have no order. Check: `cargo nextest run -p resolve`.

- The parameters of a struct and its field types share one scope. A second field with one name is `S002`. A variant name is in no scope: a second variant of one enum with the name is `S002` at it. Check: `cargo nextest run -p resolve`.

- A variant path `X::Y`, also as the callee of a call, resolves `X` by the ordinary scoping, so a local or a parameter `X` shadows an enum item. When `X` is an enum item, `Y` names a variant, else `S003` at `Y`. Any other `X`, also a `type` alias of an enum, is `S003` at the start of the path. `Resolved::variant` gives the enum item and the variant index of a path, by the node id of its first name. A call of a path still takes a call site. A call of a variant path takes the position of the path, also in parentheses (design section 6.2), as Lean `pathCall` does. The texts equal those of Lean. Check: `cargo nextest run -p resolve`.

- A `match` resolves its scrutinee, then its arms in source order. The path of a variant pattern resolves as a variant path in an expression. The binders of a pattern are locals in a new scope that holds only the value of their arm. So a binder shadows an outer name, and the path resolves before the binders. A second binder with one name in one pattern is `S002` at it. A binder `_` declares no name. A binder of a signature is not a parameter, so it does not make a `fn` generic. Check: `cargo nextest run -p resolve`.

- An `import` declares its alias in the item scope of its file. A dependency that is not in the alias table of the file is `S003` "Unknown dependency" at it. An import and another item of one name are `S002` "Second import alias" at the later name. The later item then takes the name. A path resolves its first part by the ordinary scoping, as Lean `pathRef` does. An import gives the `pub` item of the package, and an import alias is no item of a path. Else the path is `S003` at the second part. Its text is "Private item" for an item without `pub`, "File of a package" for a stem, and else "No item in the package". In a path of three parts, that item must be an enum. A first part `std` without a declaration is the built-in package, as Lean `stdPath`. `std::prelude::x` gives the prelude declaration of `x`. Each other path of `std` is `S003` "No item in the package" at its second part, or at `x` when only `x` is no prelude name. Each declaration of `std` shadows the package. Outside a path, `std` gets the texts of an import alias. The resolver rewrites a path to an item, a type path, and a module path as a name with the text of the path. Thus the later crates see no path to an item. Each step is one look-up in a map. Check: `cargo nextest run -p resolve` and the `check` files with a `DEPS` line.

- The prelude has the names of slice 1, `Unit` and `len` of the containers of slice 2, `Type` and `data_bits` of the types as values, and `String`, `List`, `list`, `push`, `pop`, and `str`. It also has the memory functions `read_port` and `write_port`, the function `diagnostic`, the handle type families `Reg`, `Wire`, `Input`, `Mem`, and `Instance`, the function `read`, and the prelude structs `ReadResponse`, `FieldInfo`, `TypeInfo`, `VariantInfo`, `PortKey`, and `PortInfo`. Slice 6b adds the type `Domain` and the function `reset`. No prelude name of a later slice remains. The first argument of `Instance` resolves by the ordinary scoping to a module item. Another first argument is `S003` at its start, and this error replaces each `S003` in that argument, as Lean `indexArgs` does. Check: `cargo nextest run -p resolve`.

- A `fn` item is generic when it has a `comptime` parameter. It is also generic when a parameter type or its result type names one of its parameters, as Lean `generic` says. A name of an item in the signature does not make it generic. The resolver also gives each `fn` item its short form once (`Decl::form`, ADR 0043), as Lean `Resolve.forms` does. A parameter with the written `comptime` mark is inferable when the type of a source names it in a deducible position. Pass 4 and pass 5 read the form and compute it nowhere else. A function type resolves its parameter types and its result type as types, and it declares no name. A function name in an expression resolves to its item. Check: `cargo nextest run -p resolve`.

- The function name of a receiver call resolves in the item scope, then in the prelude, and never to a local. A path after the dot resolves as the callee path of a plain call. The resolver rewrites a path to a function as a name with the text of the path. Its target must be a function only when the path resolves without an error. A target that is no function is `S003` at the name or the start of the path. Its text names the kind of the target, as Lean `Resolve.method` does (ADR 0046). Check: `cargo nextest run -p resolve`.

- A builtin `@TypeOf(x)`, `@typeInfo(T)`, `@Struct(fs)`, `@field(x, k)`, or `@ports(h)` resolves its operands in source order, as ordinary expressions, also in a type position. A call in a type position resolves as the call expression of the same text, with its call site. Its callee follows the scoping of an expression. It has no target and no call site of its own. An unknown name in an operand is `S003`. A builtin in the signature of a `fn` makes it generic when its operands name a parameter, also in a type: `fn f(x: UInt[8]) -> @TypeOf(x)` is generic. Check: `cargo nextest run -p resolve`.

- The call site of a call or a receiver call is its number in the pre-order of its item body, from 0. Lean `Resolve` gives the same number. A node comes before its children, and the receiver comes before the arguments. Check: `cargo nextest run -p resolve` and the comparison with `silicon-check elab`.

- An `extern module` resolves its key in the extern entries of the workspace. A key without an entry is `S003` "Unknown extern key" at the string. `Resolved::extern_entry` gives the entry of an extern item. An extern is a module for the module of an `instance`. Check: `cargo nextest run -p resolve`.

- The paths of an attachment resolve in the scope of the file, as Lean `contractRef`. A path is `a::C` with an import alias `a` of a package with a `lean` entry, else `S003` "Contract path" or "Contract without Lean modules". Its arguments resolve in the scope of the parameters. `Resolved::attachment` gives the package and the Lean name of each path (slice 6a). Check: `cargo nextest run -p resolve` and the source suites.

- The errors of pass 2 come before the errors of pass 3. Each pass reports in position order. Check: `cargo nextest run -p resolve`.

- The walk runs through `parse::on_stack` with the syntax depth of the parse. This crate does not size a stack. The result is safe to drop on any stack, because it owns a plain AST with no `rowan` tree. Check: `cargo nextest run -p resolve`.

- The crate uses no `HashMap` and no `HashSet`. Output order comes from the position. Check: `just clippy`.

- Non-test code has no `unwrap`, no `expect`, and no panic on user input. Check: `just clippy`.

- The prelude structs are struct items after the user items, in the order of design section 5.6, so the user items keep their indices. The prelude is the namespace `prelude` of the built-in package `std`, and `std::prelude::x` names its declaration `x` past a user item `x`. The resolver builds them already resolved. Their names point to the prelude types, to the other prelude structs, and to their own parameters. They never go through the item scope. Thus a user `struct Bool`, `type Type`, or `struct FieldInfo` does not change them. A user item of one of these names shadows the name. `Resolved::is_prelude_item` tells each one. They have no source position, so a pass that orders by position skips them. Check: `cargo nextest run -p resolve`.

## Dependencies

This crate uses `parse` for the AST, the positions, and the front-end thread, and `package` for the workspace. `Resolved::ids` keeps the `PackageId` of each package for the serialization of `elab`. `Resolved::map_path` keeps the path in the map of each package for the records of `elab`. The later crate `typeck` reads the resolved AST.

## How to test

Run `cargo nextest run -p resolve`, then `just check` from the repository root.
