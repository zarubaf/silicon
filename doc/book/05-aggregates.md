# Aggregates and types

A port of chapter 2 holds one number or one `Bool`. This chapter groups values in tuples, arrays, and structs. Such a value is an aggregate. Then the chapter makes a type a value of elaboration, so one module serves many types. The last sections give the other static values that a generator uses: strings, lists, and functions.

The examples are in [`tests/source/book/ch05/`](../../tests/source/book/ch05). The link above an example names its file.

## Tuples

A tuple holds a fixed number of values, and each value has its own type. [`tuple.si`](../../tests/source/book/ch05/tuple.si) uses one to return two results from a function:

```si ch05/tuple.si#add
fn add_carry(a: UInt[8], b: UInt[8]) -> (UInt[8], Bool) {
    let wide = resize(UInt[9], a) +% resize(UInt[9], b);
    return (resize(UInt[8], wide), wide > 255);
}
module Add() domains() {
    input a: UInt[8];
    input b: UInt[8];
    output sum: UInt[8];
    output carry: Bool;
    let result = add_carry(a, b);
    sum := result.0;
    carry := result.1;
}
```

`(UInt[8], Bool)` is the type of a tuple with two elements. `(a, b)` makes a tuple, and `.0` and `.1` select its elements. A tuple with one element has a comma: `(a,)`. The empty tuple `()` is the unit value, and its type is `()` too.

An aggregate is a tool of elaboration. The circuit has no tuple. Each element is one node of its own, as the core IR shows:

```sh
silicon elab tests/source/book/ch05/tuple.si --top 'Add()'
```

```text
(design Add
  (module Add
    (input a (bits 8))
    (input b (bits 8))
    (output carry (bits 1))
    (output sum (bits 8))
    (let add_carry$0c$0ret$0e (bits 8) (extract add_carry$0c$wide 0 8))
    (let add_carry$0c$0ret$1e (bits 1) (icmp ugt add_carry$0c$wide (const 9 255)))
    (let add_carry$0c$a (bits 8) a)
    (let add_carry$0c$b (bits 8) b)
    (let add_carry$0c$wide (bits 9) (add (concat (const 1 0) add_carry$0c$a) (concat (const 1 0) add_carry$0c$b)))
    (let result$0e (bits 8) add_carry$0c$0ret$0e)
    (let result$1e (bits 1) add_carry$0c$0ret$1e)
    (assign carry result$1e)
    (assign sum result$0e)))
```

`result$0e` and `result$1e` are the two elements of the local `result`. The field `0e` in a name is the element 0.

```si ch05/tuple.si#steps
// STEP in=(a 3 b 4) out=(carry false sum 7)
// STEP in=(a 200 b 100) out=(carry true sum 44)
```

## Arrays

An array holds a fixed number of values of one type. [`array.si`](../../tests/source/book/ch05/array.si) has an array as a port and an array as a constant:

```si ch05/array.si#weighted
const WEIGHTS: [UInt[8]; 4] = [1, 2, 4, 8];

module Weighted() domains() {
    input taps: [UInt[8]; 4];
    output total: UInt[8];
    output reversed: [UInt[8]; 4];
    let mut sum: UInt[8] = 0;
    comptime for i in 0..len(WEIGHTS) {
        sum = sum +% taps[i] *% WEIGHTS[i];
    }
    total := sum;
    reversed := [taps[3], taps[2], taps[1], taps[0]];
}
```

`[UInt[8]; 4]` is the type of an array with 4 elements of the type `UInt[8]`. The length is a static value. `[1, 2, 4, 8]` makes an array, and each literal gets the element type of the constant. `taps[i]` selects an element, and `len` gives the length.

A port of an array type is a group of ports, one for each element. In a source vector, an element has the name of the port, a dot, and the index:

```si ch05/array.si#steps
// STEP in=(taps.0 1 taps.1 1 taps.2 1 taps.3 1) out=(reversed.0 1 reversed.1 1 reversed.2 1 reversed.3 1 total 15)
// STEP in=(taps.0 1 taps.1 2 taps.2 3 taps.3 4) out=(reversed.0 4 reversed.1 3 reversed.2 2 reversed.3 1 total 49)
```

Chapter 9 has a second form for a group of ports, the port family. A body reads an entry of a family with the same form, `taps[i]`. [An array port or a port family](09-keys.md#an-array-port-or-a-port-family) tells you when to use each form.

### The index is static

`i` in `taps[i]` is the variable of a `comptime for`, so it is a static value. [`array_index.si`](../../tests/source/book/ch05/array_index.si) uses an input as the index:

```si ch05/array_index.si
// Chapter 5: an index is a static value. A hardware value cannot select an element.
// TOP Pick()
module Pick() domains() {
    input taps: [UInt[8]; 4];
    input sel: UInt[2];
    output y: UInt[8];
    // expected-error S005 @+2
    // expected-message: `sel` is a port; write a static value at a static position, for example a literal, a `const`, or a `comptime` parameter
    y := taps[sel];
}
```

This is the stage rule of chapter 3 again: an index is a static position. In SystemVerilog, `taps[sel]` is a multiplexer that the tool builds for you. In Silicon, an index only selects one of the nodes that exist. A selection by a signal is hardware, and you build it. [`array_mux.si`](../../tests/source/book/ch05/array_mux.si) builds it with a loop:

```si ch05/array_mux.si#pick
fn select(comptime N: Nat, items: [UInt[8]; N], sel: UInt[8]) -> UInt[8] {
    let mut result = items[0];
    comptime for i in 1..N {
        result = if (sel == i) { items[i] } else { result };
    }
    return result;
}
module Pick() domains() {
    input taps: [UInt[8]; 4];
    input sel: UInt[8];
    output y: UInt[8];
    y := select(4, taps, sel);
}
```

The function makes a chain of multiplexers, one for each element. An index out of range selects the element 0 here. That decision is yours, and it is visible in the source. [The package `base`](10-packages.md#the-package-base) has library functions for this selection, with one name for each such decision. A memory is the other way to select by a signal, and chapter 6 shows it.

A static index out of range is an error with the code `S013`. The array has no element that the index can name.

### An array in a register

A register, a wire, and a port can have a tuple, an array, or a struct as their type. [`array_reg.si`](../../tests/source/book/ch05/array_reg.si) keeps the last `N` values of its input:

```si ch05/array_reg.si#window
module Window(comptime N: Nat) {
    input x: UInt[8];
    output window: [UInt[8]; N];
    reg line: [UInt[8]; N] = [UInt[8]; N]();
    let mut shifted = [UInt[8]; N]();
    shifted[0] = x;
    comptime for i in 1..N {
        shifted[i] = line[i - 1];
    }
    line := shifted;
    window := line;
}
```

Three constructs are new:

- `[UInt[8]; N]()` is the zero of the array type. A type with empty parentheses gives the value with 0 in each number and `false` in each `Bool`.
- `shifted[0] = x;` replaces one element of a `let mut` local. The `=` of chapter 3 also accepts an element or a field of such a local as its target.
- `line := shifted;` binds the whole register with one `:=`.

A `:=` can bind the parts too. [`array_part.si`](../../tests/source/book/ch05/array_part.si) binds the elements of a register one by one:

```si ch05/array_part.si
// Chapter 5: a `:=` can bind one element of a register, and each element has one binding.
// TOP Window()
module Window() {
    input x: UInt[8];
    output first: UInt[8];
    reg line: [UInt[8]; 2] = [0, 0];
    line[0] := x;
    line[1] := line[0];
    first := line[1];
}
// STEP in=(clock$0rst true x 5) out=(first 0)
// STEP in=(clock$0rst false x 7) out=(first 0)
// STEP in=(clock$0rst false x 9) out=(first 0)
// STEP in=(clock$0rst false x 1) out=(first 7)
```

A `:=` target is a register, a wire, or an output, or a part of one with static steps. Each leaf has exactly one binding. A leaf without a binding is the error `S018`, and a register leaf does not hold its value. To bind the whole value from one place, build it in a `let mut` local, as `array_reg.si` does. Then bind the register one time.

## Structs

A struct gives names to the parts of a value. [`struct.si`](../../tests/source/book/ch05/struct.si) declares a pixel:

```si ch05/struct.si#pixel
struct Pixel {
    red: UInt[8],
    green: UInt[8],
    blue: UInt[8],
}
```

```si ch05/struct.si#blend
module Blend() domains() {
    input a: Pixel;
    input b: Pixel;
    output mix: Pixel;
    output same: Bool;
    mix := Pixel { red: a.red, green: b.green, blue: b.blue };
    same := a == b;
}
```

A `struct` item has a name and a list of fields with their types. Its uses follow from that:

- The name is a type. `input a: Pixel;` is a port of this type.
- `Pixel { red: r, green: g, blue: b }` makes a value. This form is a record literal, and each entry names its field.
- `a.red` selects a field.
- `==` and `!=` compare two values of one aggregate type, element by element. The hardware `if` selects between two such values in the same way.

`mix` takes the red field of `a` and the other two fields of `b`.

In a source vector, a field has the name of the port, a dot, and the name of the field:

```si ch05/struct.si#steps
// STEP in=(a.red 10 a.green 20 a.blue 30 b.red 30 b.green 20 b.blue 10) out=(mix.red 10 mix.green 20 mix.blue 10 same false)
// STEP in=(a.red 1 a.green 2 a.blue 3 b.red 1 b.green 2 b.blue 3) out=(mix.red 1 mix.green 2 mix.blue 3 same true)
```

A struct type is nominal: its identity is its declaration, not its fields. [`struct_nominal.si`](../../tests/source/book/ch05/struct_nominal.si) has two structs with equal fields:

```si ch05/struct_nominal.si
// Chapter 5: two structs with equal fields are two types.
// TOP Convert()
struct Pixel {
    red: UInt[8],
    green: UInt[8],
    blue: UInt[8],
}
struct Point {
    x: UInt[8],
    y: UInt[8],
    z: UInt[8],
}
module Convert() domains() {
    input p: Point;
    output q: Pixel;
    // expected-error S010 @+2
    // expected-message: expected Pixel, but the value is hardware Point
    q := p;
}
```

A point is not a pixel, although both hold three bytes. The language has no conversion between them, so you build the pixel from the fields of the point. A tuple and an array are different: two tuple types with equal element types are one type.

### Record literals

A record literal gives each field exactly one value. The order of the entries does not matter, because each entry has the name of its field. [`record_missing.si`](../../tests/source/book/ch05/record_missing.si) forgets the field `blue`:

```si ch05/record_missing.si
// Chapter 5: a record literal gives each field a value.
// TOP Blend()
struct Pixel {
    red: UInt[8],
    green: UInt[8],
    blue: UInt[8],
}
module Blend() domains() {
    input a: Pixel;
    input b: Pixel;
    output mix: Pixel;
    // expected-error S007 @+2
    // expected-message: the record literal of `Pixel` has no value for `blue`; give it a value, or take the rest from a value with `..v`
    mix := Pixel { red: a.red, green: b.green };
}
```

A missing field is not 0. The language has no silent default, so a forgotten field is the error `S007`. A field with two values is `S007` too.

A record literal has two short forms. [`ramp.si`](../../tests/source/book/ch05/ramp.si) uses both:

```si ch05/ramp.si#ramp
struct Slope {
    value: UInt[8],
    step: UInt[8],
}
module Ramp() {
    input load: Bool;
    input step: UInt[8];
    output value: UInt[8];
    reg r: Slope = Slope { value: 0, step: 1 };
    r := if (load) { Slope { value: 0, step } } else { Slope { value: r.value +% r.step, ..r } };
    value := r.value;
}
```

- **The short entry.** `step` alone means `step: step`. The value is the name in scope with the name of the field, here the input `step`.
- **The update form.** `..r` after the last entry takes each other field from the value `r`. `Slope { value: r.value +% r.step, ..r }` thus changes `value` and keeps `step`.

The register adds its step in each cycle, and `load` sets a new step:

```si ch05/ramp.si#steps
// STEP in=(clock$0rst true load false step 0) out=(value 0)
// STEP in=(clock$0rst false load false step 0) out=(value 0)
// STEP in=(clock$0rst false load false step 0) out=(value 1)
// STEP in=(clock$0rst false load true step 5) out=(value 2)
// STEP in=(clock$0rst false load false step 0) out=(value 0)
// STEP in=(clock$0rst false load false step 0) out=(value 5)
```

The update form with the register as its base is the usual way to keep the other fields of a register, as `..r` does in `ramp.si`. A record literal of static values is a static value, so it can be a reset value, as `Slope { value: 0, step: 1 }` is.

A struct also has a positional form: `Slope(0, 1)` gives the fields in the order of the declaration. The two fields of `Slope` have one type, so `Slope(1, 0)` is a swapped value with no error. The names of a record literal make such a swap visible. [The hardware style guide](../guide/hardware-style.md#one-constructor-for-each-record) gives the rule:

- Write a record literal for a struct of three or more fields.
- Write a record literal for a struct of two fields of one type.
- Keep the positional form for a struct of one field, or of two fields of different types, as in `Byte(false, held.data)` below.
- Keep the positional form for the rows of a table.

### A part of a record register

A `:=` can bind one field of a record, as it binds one element of an array. Use this form when each field has its own logic. [`track.si`](../../tests/source/book/ch05/track.si) keeps three facts about its input:

```si ch05/track.si#track
struct Stats {
    count: UInt[8],
    last: UInt[8],
    seen: Bool,
}
module Track() {
    input hit: Bool;
    input x: UInt[8];
    output stats: Stats;
    reg r: Stats = Stats { count: 0, last: 0, seen: false };
    r.count := if (hit) { r.count +% 1 } else { r.count };
    r.last := if (hit) { x } else { r.last };
    r.seen := r.seen || hit;
    stats := r;
}
```

```si ch05/track.si#steps
// STEP in=(clock$0rst true hit false x 0) out=(stats.count 0 stats.last 0 stats.seen false)
// STEP in=(clock$0rst false hit true x 7) out=(stats.count 0 stats.last 0 stats.seen false)
// STEP in=(clock$0rst false hit false x 9) out=(stats.count 1 stats.last 7 stats.seen true)
// STEP in=(clock$0rst false hit true x 3) out=(stats.count 1 stats.last 7 stats.seen true)
// STEP in=(clock$0rst false hit false x 0) out=(stats.count 2 stats.last 3 stats.seen true)
```

Each leaf of `r` has exactly one binding, and the three bindings together cover the register. A binding of the whole `r` and a binding of `r.count` both bind the leaf `r.count`, so the two together are the error `S018`.

A register part without a binding does not keep its value. [`track_free.si`](../../tests/source/book/ch05/track_free.si) forgets `r.last`:

```si ch05/track_free.si
// Chapter 5: a register part without a binding does not hold its value.
// TOP Track()
struct Stats {
    count: UInt[8],
    last: UInt[8],
    seen: Bool,
}
module Track() {
    input hit: Bool;
    input x: UInt[8];
    output stats: Stats;
    // expected-error S018 @+2
    // expected-message: the register part `r.last` has no binding and does not hold; bind it, keep it with `r.last := r.last;`, or write `..r` in a whole binding
    reg r: Stats = Stats { count: 0, last: 0, seen: false };
    r.count := if (hit) { r.count +% 1 } else { r.count };
    r.seen := r.seen || hit;
    stats := r;
}
```

A register with no `:=` at all is `S018` too, so a part follows the same rule. A forgotten binding that held its value would give a register that never changes, with no message. The message names the two forms of a hold: `r.last := r.last;` for the part, or `..r` in one binding of the whole register.

### A struct with a parameter

A struct can take static parameters, as a module does. [`struct_param.si`](../../tests/source/book/ch05/struct_param.si) has a sample with a width:

```si ch05/struct_param.si#sample
struct Sample(comptime W: Nat) {
    valid: Bool,
    data: UInt[W],
}
type Byte = Sample[8];
```

`Sample[8]` is the struct with `W` at 8. The arguments of a type stand in square brackets, as in `UInt[8]`. `Sample[8]` and `Sample[12]` are two types.

A `type` item gives a name to a type. The name is an alias: `Byte` and `Sample[8]` are one type, and each can stand for the other. The module uses both:

```si ch05/struct_param.si#gate
module Gate() {
    input x: Byte;
    input open: Bool;
    output y: Sample[8];
    reg held: Byte = Byte();
    held := if (open) { x } else { Byte(false, held.data) };
    y := held;
}
```

The reset value `Byte()` is the zero of the struct. The core IR shows what a register and a port of a struct type are in the circuit:

```sh
silicon elab tests/source/book/ch05/struct_param.si --top 'Gate()'
```

```text
(design Gate
  (module Gate
    (input clock$0clk clock)
    (input clock$0rst (bits 1))
    (input open (bits 1))
    (input x$valid (bits 1))
    (input x$data (bits 8))
    (output y$valid (bits 1))
    (output y$data (bits 8))
    (reg held$data (bits 8) clock$0clk (reset sync clock$0rst (const 8 0)))
    (reg held$valid (bits 1) clock$0clk (reset sync clock$0rst (const 1 0)))
    (next held$data (mux open x$data held$data))
    (next held$valid (mux open x$valid (const 1 0)))
    (assign y$data held$data)
    (assign y$valid held$valid)))
```

The register `held` is two registers, `held$valid` and `held$data`. Each of them has its own next value. The hardware `if` over the struct became one multiplexer for each field, and the multiplexer of `valid` has the constant `false` on one side.

```si ch05/struct_param.si#steps
// STEP in=(clock$0rst true open false x.valid false x.data 0) out=(y.valid false y.data 0)
// STEP in=(clock$0rst false open true x.valid true x.data 7) out=(y.valid false y.data 0)
// STEP in=(clock$0rst false open false x.valid true x.data 9) out=(y.valid true y.data 7)
// STEP in=(clock$0rst false open false x.valid true x.data 9) out=(y.valid false y.data 7)
```

## Types are values

In `UInt[8]`, `Pixel`, and `Sample[8]`, a type is the result of an expression. A type is in fact a static value, and `Type` is the type of such a value. The command `eval` shows it:

```sh
silicon eval tests/source/book/ch05/struct_param.si 'Byte == Sample[8]'
silicon eval tests/source/book/ch05/struct_param.si 'Sample[4] == Sample[8]'
silicon eval tests/source/book/ch05/struct_param.si 'data_bits(Sample[12])'
silicon eval tests/source/book/ch05/struct_param.si 'Sample[12]()'
```

```text
(bool true)
(bool false)
(int 13)
(record (struct root Sample ((int 12))) ((bool false) (uint 12 0)))
```

Three operations take a type:

- `==` and `!=` compare two types.
- `data_bits(T)` gives the number of bits of the type `T`.
- `T()` gives the zero of the type `T`.

A static value can be a parameter. A parameter of the type `Type` thus makes a module generic. The next section builds such a module in four steps.

## A generic module, step by step

### Step 1: the module for one type

[`hold_fixed.si`](../../tests/source/book/ch05/hold_fixed.si) keeps the last value that it got with `load`:

```si ch05/hold_fixed.si#hold
module Hold() {
    input load: Bool;
    input x: UInt[8];
    output y: UInt[8];
    reg value: UInt[8] = 0;
    value := if (load) { x } else { value };
    y := value;
}
```

The module is correct, but it serves only a `UInt[8]`. A second module for a pixel differs in four places: the types of the two ports, the type of the register, and the reset value. The logic is the same.

### Step 2: the type becomes a parameter

[`hold_type.si`](../../tests/source/book/ch05/hold_type.si) names the type `T` and takes it as a parameter:

```si ch05/hold_type.si#hold
module Hold(comptime T: Type) {
    input load: Bool;
    input x: T;
    output y: T;
    reg value: T = T();
    value := if (load) { x } else { value };
    y := value;
}
```

Each `UInt[8]` became `T`, and the reset value `0` became `T()`. The fourth change is easy to forget. [`hold_literal.si`](../../tests/source/book/ch05/hold_literal.si) keeps the literal `0` and selects the type `Bool`:

```si ch05/hold_literal.si
// Chapter 5: a literal reset value does not fit each type.
// TOP Top()
module Hold(comptime T: Type) {
    input load: Bool;
    input x: T;
    output y: T;
    // expected-error S010 @+2
    // expected-message: expected Bool, but the value is Int
    reg value: T = 0;
    value := if (load) { x } else { value };
    y := value;
}
module Top() {
    input load: Bool;
    input x: Bool;
    output y: Bool;
    instance hold = Hold(Bool);
    hold.load := load;
    hold.x := x;
    y := hold.y;
}
```

The literal `0` is an integer, and it fits a `UInt[8]`. It is not a `Bool`, and it is not a pixel. The module with `= 0` is generic only in its syntax. `T()` is the zero of each type that a register can hold, so the module needs it.

This error comes from the instantiation `Hold(Bool)`, not from the module alone. Chapter 3 showed the same effect for a width: the compiler checks a body for each set of arguments. A generic module has no check that covers each possible type. Thus test a generic module with each kind of type that it must serve.

A parent passes the type as an argument:

```si ch05/hold_type.si#top
module Top() {
    input load: Bool;
    input x: UInt[8];
    output y: UInt[8];
    instance hold = Hold(UInt[8]);
    hold.load := load;
    hold.x := x;
    y := hold.y;
}
```

The file needs this parent, because a top selection takes only literals. A type is not a literal:

```sh
silicon elab tests/source/book/ch05/hold_type.si --top 'Hold(UInt[8])'
```

```text
silicon: the top selection `Hold(UInt[8])` is not a module name with literal arguments
```

A generic module is thus never the top of a design. A top with a fixed interface instantiates it.

### Step 3: one module, three types

[`hold_use.si`](../../tests/source/book/ch05/hold_use.si) uses the module of step 2 for a number, a struct, and a tuple:

```si ch05/hold_use.si#top
type Flags = (Bool, Bool);

module Top() {
    input load: Bool;
    input level: UInt[8];
    input color: Pixel;
    input flags: Flags;
    output last_level: UInt[8];
    output last_color: Pixel;
    output last_flags: Flags;
    instance a = Hold(UInt[8]);
    instance b = Hold(Pixel);
    instance c = Hold(Flags);
    a.load := load;
    b.load := load;
    c.load := load;
    a.x := level;
    b.x := color;
    c.x := flags;
    last_level := a.y;
    last_color := b.y;
    last_flags := c.y;
}
```

The tuple type has a name, `Flags`, and the argument uses the name. An argument is an expression, and in an expression `(Bool, Bool)` is a tuple of two types, not a tuple type. The `type` item states that the text is a type.

Each type gives one instantiation, and each has an emitted name:

```sh
silicon names tests/source/book/ch05/hold_use.si --top 'Top()'
```

```text
(module Hold$0h16bffe327fdc66fb root Hold ((type (uint 8))) root 8 1)
(module Hold$0h27e24a396f52c19e root Hold ((type (struct root Pixel ()))) root 8 1)
(module Hold$0h35cb1fae0cabd523 root Hold ((type (tuple (bool bool)))) root 8 1)
(module Top root Top () root 19 1)
```

These names have the digest form of chapter 4. A type has no short text for a name, so the name holds 16 hexadecimal digits of a digest. The name map is the way back: the list after the name `Hold` gives the argument in full. `(type (struct root Pixel ()))` is the struct `Pixel`.

```si ch05/hold_use.si#steps
// STEP in=(clock$0rst true color.red 1 color.green 2 color.blue 3 flags.0 true flags.1 false level 1 load false) out=(last_color.red 0 last_color.green 0 last_color.blue 0 last_flags.0 false last_flags.1 false last_level 0)
// STEP in=(clock$0rst false color.red 1 color.green 2 color.blue 3 flags.0 true flags.1 false level 1 load true) out=(last_color.red 0 last_color.green 0 last_color.blue 0 last_flags.0 false last_flags.1 false last_level 0)
// STEP in=(clock$0rst false color.red 9 color.green 9 color.blue 9 flags.0 false flags.1 false level 9 load false) out=(last_color.red 1 last_color.green 2 last_color.blue 3 last_flags.0 true last_flags.1 false last_level 1)
```

### Step 4: a parameter with the type of another parameter

[`hold_reset.si`](../../tests/source/book/ch05/hold_reset.si) adds a reset value that the parent selects, a check of the size, and an output that compares two values:

```si ch05/hold_reset.si#hold
module Hold(comptime T: Type, comptime Reset: T) {
    input load: Bool;
    input x: T;
    output y: T;
    output changed: Bool;
    static_assert(data_bits(T) <= 64, "Hold keeps at most 64 bits, but " + str(data_bits(T)) + " bits were asked");
    reg value: T = Reset;
    value := if (load) { x } else { value };
    y := value;
    changed := load && x != value;
}
```

- `comptime Reset: T` is a parameter whose type is the parameter before it. The argument for `Reset` must be a value of the type that the first argument names.
- `data_bits(T)` in the `static_assert` rejects a type that is too large for this module. The message joins strings with `+` and `str`, which [the section on strings](#strings) explains.
- `x != value` compares two values of the type `T`, element by element.

The parent passes a number for a `UInt[8]` and a pixel for a `Pixel`:

```si ch05/hold_reset.si#top
module Top() {
    input load: Bool;
    input level: UInt[8];
    input color: Pixel;
    output last_level: UInt[8];
    output last_color: Pixel;
    output changed: Bool;
    instance a = Hold(UInt[8], 100);
    instance b = Hold(Pixel, Pixel { red: 255, green: 255, blue: 255 });
    a.load := load;
    b.load := load;
    a.x := level;
    b.x := color;
    last_level := a.y;
    last_color := b.y;
    changed := a.changed || b.changed;
}
```

```si ch05/hold_reset.si#steps
// STEP in=(clock$0rst true color.red 1 color.green 2 color.blue 3 level 1 load false) out=(changed false last_color.red 0 last_color.green 0 last_color.blue 0 last_level 0)
// STEP in=(clock$0rst false color.red 1 color.green 2 color.blue 3 level 1 load false) out=(changed false last_color.red 255 last_color.green 255 last_color.blue 255 last_level 100)
// STEP in=(clock$0rst false color.red 1 color.green 2 color.blue 3 level 1 load true) out=(changed true last_color.red 255 last_color.green 255 last_color.blue 255 last_level 100)
// STEP in=(clock$0rst false color.red 1 color.green 2 color.blue 3 level 1 load true) out=(changed false last_color.red 1 last_color.green 2 last_color.blue 3 last_level 1)
```

The second step shows the reset values: 100, and a pixel with 255 in each field.

The module accepts each hardware data type. These are `Bool`, `UInt`, `SInt`, `()`, and each tuple, array, and struct of them. Other types exist only in elaboration, for example `Int` and `Type` itself. [`hold_not_data.si`](../../tests/source/book/ch05/hold_not_data.si) passes `Int` to the module of step 2:

```si ch05/hold_not_data.si
// Chapter 5: a port needs a hardware data type.
// TOP Top()
module Hold(comptime T: Type) {
    input load: Bool;
    // expected-error S010 @+2
    // expected-message: a port, a register, and a wire need a hardware data type, not `Int`; use a fixed-width type, for example `UInt[8]`
    input x: T;
    output y: T;
    reg value: T = T();
    value := if (load) { x } else { value };
    y := value;
}
module Top() {
    input load: Bool;
    output y: Bool;
    instance hold = Hold(Int);
    hold.load := load;
    hold.x := 5;
    y := hold.y == 5;
}
```

A port, a register, and a wire need a type with a fixed number of bits.

### A generic function

A function takes a type in the same way. [`generic_fn.si`](../../tests/source/book/ch05/generic_fn.si) has the function `select` of the section on arrays, now for each element type:

```si ch05/generic_fn.si#select
fn select(comptime T: Type, comptime N: Nat, items: [T; N], sel: UInt[8]) -> T {
    let mut result = items[0];
    comptime for i in 1..N {
        result = if (sel == i) { items[i] } else { result };
    }
    return result;
}
module Pick() domains() {
    input colors: [Pixel; 3];
    input levels: [UInt[4]; 2];
    input sel: UInt[8];
    output color: Pixel;
    output level: UInt[4];
    color := select(Pixel, 3, colors, sel);
    level := select(UInt[4], 2, levels, sel);
}
```

The result type `T` and the parameter type `[T; N]` use the two static parameters. One function builds a multiplexer of pixels and a multiplexer of numbers:

```si ch05/generic_fn.si#steps
// STEP in=(colors.0.red 1 colors.0.green 2 colors.0.blue 3 colors.1.red 4 colors.1.green 5 colors.1.blue 6 colors.2.red 7 colors.2.green 8 colors.2.blue 9 levels.0 10 levels.1 11 sel 1) out=(color.red 4 color.green 5 color.blue 6 level 11)
// STEP in=(colors.0.red 1 colors.0.green 2 colors.0.blue 3 colors.1.red 4 colors.1.green 5 colors.1.blue 6 colors.2.red 7 colors.2.green 8 colors.2.blue 9 levels.0 10 levels.1 11 sel 2) out=(color.red 7 color.green 8 color.blue 9 level 10)
```

The first port is an array of structs. The name of a part in a source vector has one step for each level: `colors.1.red` is the field `red` of the element 1.

## Strings

A string is a static value of the type `String`. It exists only in elaboration: no port and no register holds a string. A string serves a message, and later chapters use it for the name of a port. [`strings.si`](../../tests/source/book/ch05/strings.si) has a function that describes a type:

```si ch05/strings.si#describe
struct Pixel {
    red: UInt[8],
    green: UInt[8],
    blue: UInt[8],
}
comptime fn describe(T: Type) -> String {
    return if (T == Bool) { "one flag" } else { str(data_bits(T)) + " bits" };
}
```

Four operations work on strings:

- `+` joins two strings.
- `str(n)` gives the decimal text of a static integer.
- `len(s)` gives the number of characters.
- `s[i]` gives a string with the character `i` only.

```sh
silicon eval tests/source/book/ch05/strings.si 'describe(UInt[12])'
silicon eval tests/source/book/ch05/strings.si 'describe(Bool)'
silicon eval tests/source/book/ch05/strings.si '"sum" + "_" + str(4 * 2)'
silicon eval tests/source/book/ch05/strings.si 'len("sum")'
```

```text
(string "12 bits")
(string "one flag")
(string "sum_8")
(int 3)
```

The message of a `static_assert` is such an expression. The module `Hold` of step 4 computes its message from the type that it got. [`hold_wide.si`](../../tests/source/book/ch05/hold_wide.si) passes an array of 72 bits:

```si ch05/hold_wide.si
// Chapter 5: the message of a `static_assert` is a string that elaboration computes.
// TOP Top()
module Hold(comptime T: Type, comptime Reset: T) {
    input load: Bool;
    input x: T;
    output y: T;
    // expected-error S014 @+2
    // expected-message: static assertion failed: Hold keeps at most 64 bits, but 72 bits were asked
    static_assert(data_bits(T) <= 64, "Hold keeps at most 64 bits, but " + str(data_bits(T)) + " bits were asked");
    reg value: T = Reset;
    value := if (load) { x } else { value };
    y := value;
}
module Top() {
    input load: Bool;
    input x: [UInt[8]; 9];
    output y: [UInt[8]; 9];
    instance h = Hold([UInt[8]; 9], [UInt[8]; 9]());
    h.load := load;
    h.x := x;
    y := h.y;
}
```

The message names the number that broke the limit. A user of the module thus sees the cause without a look into the module.

## Lists

An array has a fixed length. A list grows and shrinks while elaboration runs. [`list.si`](../../tests/source/book/ch05/list.si) computes a list of weights:

```si ch05/list.si#powers
comptime fn powers(n: Nat) -> List[Nat] {
    let mut result = list(Nat);
    comptime for i in 0..n {
        result.push(1 << i);
    }
    return result;
}
```

`List[Nat]` is the type of a list of `Nat` values. Five operations work on a list:

- `list(T)` makes an empty list with the element type `T`.
- `push(xs, x)` adds `x` at the end of the list `xs`.
- `pop(xs)` removes the last element and gives it as the result. A `pop` of an empty list is an error with the code `S013`.
- `len(xs)` gives the length.
- `xs[i]` selects an element with a static index.

```sh
silicon eval tests/source/book/ch05/list.si 'powers(5)'
```

```text
(list nat ((int 1) (int 2) (int 4) (int 8) (int 16)))
```

The module uses the list as a table of constants:

```si ch05/list.si#weighted
module Weighted() domains() {
    input taps: [UInt[8]; 4];
    output total: UInt[8];
    let weights = powers(4);
    let mut sum: UInt[8] = 0;
    comptime for i in 0..weights.len() {
        sum = sum +% taps[i] *% weights[i];
    }
    total := sum;
}
```

The function writes `result.push(1 << i)`, not `push(result, 1 << i)`. Both forms are valid, and the section on receiver calls explains the first.

A list is a static value. It can hold numbers, strings, types, and functions. It cannot hold a hardware value. [`list_hw.si`](../../tests/source/book/ch05/list_hw.si) puts an input into a list:

```si ch05/list_hw.si
// Chapter 5: a list holds no hardware value.
// TOP Collect()
module Collect() domains() {
    input a: UInt[8];
    output y: UInt[8];
    let mut values = list(UInt[8]);
    // expected-error S011 @+2
    // expected-message: a list holds no hardware value
    values.push(a);
    y := values[0];
}
```

For hardware values, use an array with a `let mut` local, as `array_reg.si` does. Its length is known before the loop starts. Chapter 8 shows a list that holds registers and instances.

## Receiver calls

`x.f(a)` is a second way to write the call `f(x, a)`. The value before the dot is the receiver. [`receiver.si`](../../tests/source/book/ch05/receiver.si) uses this form for the two functions of chapter 3:

```si ch05/receiver.si#clamp
fn max(comptime W: Nat, a: UInt[W], b: UInt[W]) -> UInt[W] {
    return if (a > b) { a } else { b };
}
fn min(comptime W: Nat, a: UInt[W], b: UInt[W]) -> UInt[W] {
    return if (a < b) { a } else { b };
}
module Clamp() domains() {
    input x: UInt[8];
    input low: UInt[8];
    input high: UInt[8];
    output y: UInt[8];
    output wide: UInt[16];
    y := x.max(8, low).min(8, high);
    wide := y.resize(UInt[16]);
}
```

The call `x.max(8, low)` means `max(8, x, low)`. The receiver goes to the first parameter without `comptime`, and the static arguments stay in the parentheses. A chain of receiver calls reads from left to right, in the order of the data. The nested form `min(8, max(8, x, low), high)` reads from the inside out.

The functions of the language follow the same rule: `y.resize(UInt[16])` is `resize(UInt[16], y)`, and `xs.len()` is `len(xs)`.

A receiver call is only a way to write a call. The language has no methods and no classes. The name after the dot is a usual function of the file or of the language. The type of the receiver does not select it.

A path can also name the function after the dot. [`receiver_path.si`](../../tests/source/book/ch05/receiver_path.si) names `resize` of the prelude by its path:

```si ch05/receiver_path.si#widen
module Widen() domains() {
    input x: UInt[8];
    output y: UInt[16];
    y := x.std::prelude::resize(UInt[16]);
}
```

`x.std::prelude::resize(UInt[16])` is the call `std::prelude::resize(UInt[16], x)`. A path also names a function of a package, as in `insn.b::reverse()` of [chapter 10](10-packages.md#the-package-base). A name after a dot with parentheses is always a function. This holds also when a struct has a field with that name.

## `mut` parameters

A function gets a copy of each argument. It cannot change a local of its caller, with one exception: a parameter with `mut`. [`mut.si`](../../tests/source/book/ch05/mut.si) has a function that updates two locals:

```si ch05/mut.si#stats
fn track(mut low: UInt[8], mut high: UInt[8], x: UInt[8]) -> () {
    low = if (x < low) { x } else { low };
    high = if (x > high) { x } else { high };
    return ();
}
module Stats() domains() {
    input taps: [UInt[8]; 4];
    output low: UInt[8];
    output high: UInt[8];
    let mut least = taps[0];
    let mut most = taps[0];
    comptime for i in 1..4 {
        track(least, most, taps[i]);
    }
    low := least;
    high := most;
}
```

A `mut` parameter takes a `let mut` local of the caller, or an element or a field of one. The specs call the parameter a `mut` formal and its argument a `mut` actual, and the messages use these words. The call copies the value in, the body changes its copy with `=`, and the return writes the copy back. In the loop, each call replaces `least` and `most`, as an assignment does.

The stages do not change. `least` is a name of elaboration that points to a node, and each call points it to a new multiplexer. No register is in this module. `mut` is to a function what `let mut` is to a module body.

The function has the result type `()`, because its work is the change of its arguments. It still ends with a `return`, which gives the unit value.

Note: the v0.1 language proposal lets a function with the result type `()` end without a `return`. The compiler needs `return ();` at the end of each such function. It rejects the short form `return;` too. [Issue #651](https://github.com/zarubaf/silicon/issues/651) tracks the decision.

The built-in `push` and `pop` take their list as a `mut` parameter. This explains why `result` in `powers` is a `let mut` local.

### One change at a time

[`mut_window.si`](../../tests/source/book/ch05/mut_window.si) removes the last element of a list, doubles it, and adds it again, in one statement:

```si ch05/mut_window.si
// Chapter 5: one call does not change a local in two places.
// TOP Scale()
module Scale() domains() {
    input x: UInt[8];
    output y: UInt[8];
    let mut gains = list(Nat);
    gains.push(3);
    // expected-error S008 @+2
    // expected-message: the root of this `mut` actual is pending in its window
    gains.push(gains.pop() * 2);
    y := x *% gains[0];
}
```

The outer call is a receiver call, so its receiver `gains` comes first. `gains` is the `mut` argument of `push`, and the call fixes it before it computes the other argument. That other argument then changes `gains` with `pop`. One local then has two changes in progress at one time, and the language does not permit that.

The message calls this time the window of the `mut` argument. The window starts at the `mut` argument, and it ends after the last argument of the call. `S008` is the code of this rule: in the window, no other call and no assignment changes the same local.

An argument before the `mut` argument is thus outside the window. [`mut_window_order.si`](../../tests/source/book/ch05/mut_window_order.si) has a function with its `mut` parameter in the last position:

```si ch05/mut_window_order.si#scale
fn append(x: Nat, mut xs: List[Nat]) -> () {
    xs.push(x);
    return ();
}
module Scale() domains() {
    input x: UInt[8];
    output y: UInt[8];
    let mut gains = list(Nat);
    gains.push(3);
    append(gains.pop() * 2, gains);
    y := x *% gains[0];
}
```

`gains.pop()` is complete before the window of `gains` starts, so this call is valid. The receiver call `gains.push(...)` cannot have this order, because a receiver comes first.

The rule removes a question that has no good answer: which of the two changes counts. The fix that works for each order is a local. It ends the first change before the second starts. [`mut_window_fixed.si`](../../tests/source/book/ch05/mut_window_fixed.si) has it:

```si ch05/mut_window_fixed.si#scale
module Scale() domains() {
    input x: UInt[8];
    output y: UInt[8];
    let mut gains = list(Nat);
    gains.push(3);
    let last = gains.pop();
    gains.push(last * 2);
    y := x *% gains[0];
}
```

## Function values

The name of a function is a static value. A local, a list, and a parameter can hold it. [`fn_value.si`](../../tests/source/book/ch05/fn_value.si) has two functions with one signature:

```si ch05/fn_value.si#ops
fn double(x: UInt[8]) -> UInt[8] {
    return x +% x;
}
fn invert(x: UInt[8]) -> UInt[8] {
    return ~x;
}
```

A module takes one of them as a parameter:

```si ch05/fn_value.si#map
module Map(comptime N: Nat, comptime Op: fn (UInt[8]) -> UInt[8]) domains() {
    input x: [UInt[8]; N];
    output y: [UInt[8]; N];
    let mut result = [UInt[8]; N]();
    comptime for i in 0..N {
        result[i] = Op(x[i]);
    }
    y := result;
}
```

`fn (UInt[8]) -> UInt[8]` is a function type: the parameter types, then the result type. `Op(x[i])` calls the function that the parameter holds. The parent selects the operation:

```si ch05/fn_value.si#top
module Top() domains() {
    input x: [UInt[8]; 2];
    output doubled: [UInt[8]; 2];
    output inverted: [UInt[8]; 2];
    instance d = Map(2, double);
    instance i = Map(2, invert);
    d.x := x;
    i.x := x;
    doubled := d.y;
    inverted := i.y;
}
```

```sh
silicon names tests/source/book/ch05/fn_value.si --top 'Top()'
```

```text
(module Map$0h8f7310fe67a74fb1 root Map ((int 2) (function root invert)) root 12 1)
(module Map$0hc36a05d314c1142a root Map ((int 2) (function root double)) root 12 1)
(module Top root Top () root 23 1)
```

A function is not an integer or a `Bool`, so the emitted names have the digest form. The name map shows the function of each instantiation.

A function value exists only in elaboration. Each call builds the nodes of one function in the module that calls it, as each call of a helper does. The circuit has no function pointer, and a signal cannot select a function. The language has no anonymous function either: each function value is the name of a `fn` item.

A function value has no static parameters left. [`fn_generic.si`](../../tests/source/book/ch05/fn_generic.si) uses the generic `max` as a value:

```si ch05/fn_generic.si
// Chapter 5: a generic function is not a value.
// TOP Top()
fn max(comptime W: Nat, a: UInt[W], b: UInt[W]) -> UInt[W] {
    return if (a > b) { a } else { b };
}
module Top() domains() {
    input a: UInt[8];
    input b: UInt[8];
    output y: UInt[8];
    // expected-error S010 @+2
    // expected-message: `max` is generic; a generic function is not a value
    let op = max;
    y := op(8, a, b);
}
```

`max` needs a width before it is one function. Write a small function that fixes the width, for example `fn max8(a: UInt[8], b: UInt[8]) -> UInt[8]`, and pass that function.

## A larger example

[`pipeline.si`](../../tests/source/book/ch05/pipeline.si) joins the parts of this chapter. The module is a pipeline over each type. A list of functions gives its stages, and each stage has one register:

```si ch05/pipeline.si#pipeline
module Pipeline(comptime T: Type, comptime Steps: List[fn (T) -> T]) {
    input x: T;
    output y: T;
    let mut value = x;
    comptime for i in 0..Steps.len() {
        let step = Steps[i];
        reg stage: T = T();
        stage := step(value);
        value = stage;
    }
    y := value;
}
```

Read the module in four steps:

1. **The parameters.** `T` is the type of the data. `Steps` is a list of functions from `T` to `T`. The type of the second parameter uses the first.
2. **The loop.** The list has a length, so the loop runs one time for each function. An empty list gives a module that connects `x` to `y`.
3. **A stage.** `step(value)` builds the logic of one function. The register `stage` keeps its result, and `T()` is its reset value.
4. **The chain.** `value` carries the output of a stage to the next stage, as in the delay line of chapter 3.

The module does not know the type and does not know the functions. The parent in the same file gives both:

```si ch05/pipeline.si#functions
struct Pixel {
    red: UInt[8],
    green: UInt[8],
    blue: UInt[8],
}
fn darken(p: Pixel) -> Pixel {
    return Pixel { red: p.red >> 1, green: p.green >> 1, blue: p.blue >> 1 };
}
fn swap(p: Pixel) -> Pixel {
    return Pixel { red: p.blue, green: p.green, blue: p.red };
}
```

```si ch05/pipeline.si#top
module Top() {
    input x: Pixel;
    output y: Pixel;
    let mut steps = list(fn (Pixel) -> Pixel);
    steps.push(darken);
    steps.push(swap);
    instance pipeline = Pipeline(Pixel, steps);
    pipeline.x := x;
    y := pipeline.y;
}
```

The parent builds the list with `push` and passes it as one argument. A list is a static value, so it can be a module argument. The design has two stages, and a pixel needs two cycles from `x` to `y`:

```si ch05/pipeline.si#steps
// STEP in=(clock$0rst true x.red 0 x.green 0 x.blue 0) out=(y.red 0 y.green 0 y.blue 0)
// STEP in=(clock$0rst false x.red 200 x.green 100 x.blue 50) out=(y.red 0 y.green 0 y.blue 0)
// STEP in=(clock$0rst false x.red 2 x.green 4 x.blue 6) out=(y.red 0 y.green 0 y.blue 0)
// STEP in=(clock$0rst false x.red 0 x.green 0 x.blue 0) out=(y.red 25 y.green 50 y.blue 100)
// STEP in=(clock$0rst false x.red 0 x.green 0 x.blue 0) out=(y.red 3 y.green 2 y.blue 1)
```

The pixel (200, 100, 50) of the second step comes out in the fourth step. The first stage made each field half as large, and the second stage exchanged red and blue.

A third stage is one more `push` in the parent. A pipeline for another type is one more `instance` statement. The module `Pipeline` does not change for one or the other. The name map records what each instantiation got:

```sh
silicon names tests/source/book/ch05/pipeline.si --top 'Top()'
```

```text
(module Pipeline$0h36f7c1bfffcf268e root Pipeline ((type (struct root Pixel ())) (list (fn ((struct root Pixel ())) (struct root Pixel ())) ((function root darken) (function root swap)))) root 4 1)
(module Top root Top () root 31 1)
```

## The errors of this chapter

| Code | Rule | Example |
| -- | -- | -- |
| `S005` | An index does not name a port, a register, or a wire | `array_index.si` |
| `S007` | A record literal gives each field exactly one value | `record_missing.si` |
| `S008` | No second change of a local in the window of a `mut` argument | `mut_window.si` |
| `S010` | A value has the type of its use | `struct_nominal.si`, `hold_literal.si`, `hold_not_data.si`, `fn_generic.si` |
| `S011` | A list holds no hardware value | `list_hw.si` |
| `S014` | A `static_assert` condition is true | `hold_wide.si` |
| `S018` | Each leaf of a register, wire, or output has exactly one binding | `track_free.si` |

Chapter 6 adds the one part of a circuit that a signal can index: the memory.
