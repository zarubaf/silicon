# Memories

Chapter 5 ended with a limit: a signal cannot index an array. A memory is the part of a circuit that a signal can index. This chapter builds one memory with a read port and a write port. It follows one word through the ports, and it shows what the compiler builds. Then it gives three special cases: a read and a write of one word, the reset, and an address out of range. The last sections keep a struct in a word, show the errors of a first memory, and build a delay line.

The examples are in [`tests/source/book/ch06/`](../../tests/source/book/ch06). The link above an example names its file.

## A memory

[`ram.si`](../../tests/source/book/ch06/ram.si) holds 16 words of 8 bits:

```si ch06/ram.si#ram
module Ram() {
    input read_address: UInt[4];
    input read_enable: Bool;
    input write_address: UInt[4];
    input write_data: UInt[8];
    input write_enable: Bool;
    output data: UInt[8];
    output valid: Bool;
    mem store: [UInt[8]; 16];
    let response = read_port(store, read_address, read_enable);
    write_port(store, write_address, write_data, write_enable);
    data := response.data;
    valid := response.valid;
}
```

Three statements make the memory:

- `mem store: [UInt[8]; 16];` declares a memory with the name `store`. `UInt[8]` is the type of one word, and 16 is the depth: the number of words.
- `read_port(store, read_address, read_enable)` makes the read port. It takes the memory, an address, and an enable. It gives the response of the memory.
- `write_port(store, write_address, write_data, write_enable)` makes the write port. It takes the memory, an address, a word, and an enable. It gives the unit value `()`.

The brackets of the `mem` statement look like an array type, but they belong to the statement. A memory is not a value, and the name `store` is not data. The two ports are the only way to a word.

The address has the type `UInt[A]`. `A` is the number of bits that the largest address needs, and it is at least 1. A depth of 16 has the largest address 15, so the address type is `UInt[4]`. The compiler computes this type from the depth. You do not write it in the `mem` statement.

The response is a struct of the language with two fields:

| Field   | Type                 | Meaning                             |
| ------- | -------------------- | ----------------------------------- |
| `data`  | The type of one word | The word of the last read           |
| `valid` | `Bool`               | True in the cycle after such a read |

The type of the response has the name `ReadResponse[T]`, where `T` is the type of one word.

These rules hold for a memory:

- The type of a word is hardware data with 1 to 65536 bits.
- The depth is a static value from 1 to 16777216.
- Each memory has exactly one `read_port` call and exactly one `write_port` call.
- A memory uses the clock and the reset of the clock domain of its module, as a register does.

The two calls have a receiver form too, by the rule of chapter 5: `store.read_port(read_address, read_enable)`. The other examples of this chapter use it.

## The read takes one cycle

The file holds these source vectors:

```si ch06/ram.si#steps
// STEP in=(clock$0rst true read_address 0 read_enable false write_address 0 write_data 0 write_enable false) out=(data 0 valid false)
// STEP in=(clock$0rst false read_address 0 read_enable false write_address 3 write_data 70 write_enable true) out=(data 0 valid false)
// STEP in=(clock$0rst false read_address 3 read_enable true write_address 5 write_data 90 write_enable true) out=(data 0 valid false)
// STEP in=(clock$0rst false read_address 5 read_enable true write_address 0 write_data 0 write_enable false) out=(data 70 valid true)
// STEP in=(clock$0rst false read_address 0 read_enable false write_address 0 write_data 0 write_enable false) out=(data 90 valid true)
// STEP in=(clock$0rst false read_address 9 read_enable false write_address 0 write_data 0 write_enable false) out=(data 90 valid false)
```

Follow the word 70:

1. The second step writes 70 to the word 3. The word changes at the clock edge of that step.
2. The third step reads the word 3. Its output line still shows `valid` false, because an output line shows the outputs before the clock edge.
3. The fourth step shows the response: `data` is 70, and `valid` is true.

The read is synchronous. You give the address in one cycle, and you get the word in the next cycle. The fourth step also gives the next address, 5, so the fifth step shows the word 90. A read in each cycle thus gives a word in each cycle, one cycle late.

The last step has `read_enable` false. `data` keeps the word 90, although the address is 9. `valid` goes to false, because the cycle before had no read.

SystemVerilog writes a memory as an array, and `store[read_address]` in an expression is a read in the same cycle. Most RAM macros of a chip and the block RAM of an FPGA have no such read. They register the read, as this memory does. A design that needs the word in the same cycle uses an array in a register. Chapter 5 shows how to build its multiplexer.

## What the compiler builds

The core IR shows why the read behaves this way:

```sh
silicon elab tests/source/book/ch06/ram.si --top 'Ram()'
```

```text
(design Ram
  (module Ram
    (input clock$0clk clock)
    (input clock$0rst (bits 1))
    (input read_address (bits 4))
    (input read_enable (bits 1))
    (input write_address (bits 4))
    (input write_data (bits 8))
    (input write_enable (bits 1))
    (output data (bits 8))
    (output valid (bits 1))
    (reg store$0rdata (bits 8) clock$0clk (reset sync clock$0rst (const 8 0)))
    (reg store$0rvalid (bits 1) clock$0clk (reset sync clock$0rst (const 1 0)))
    (mem store (bits 8) 16 clock$0clk)
    (let response$data (bits 8) (extract store$0rdata 0 8))
    (let response$valid (bits 1) store$0rvalid)
    (let store$0raddr (bits 4) read_address)
    (let store$0ren (bits 1) read_enable)
    (next store$0rdata (mux store$0ren (read store store$0raddr) store$0rdata))
    (next store$0rvalid (and store$0ren (const 1 1)))
    (write store 0 write_address write_data (and write_enable (xor clock$0rst (const 1 1))))
    (assign data response$data)
    (assign valid response$valid)))
```

The memory of the core IR is the line `(mem store (bits 8) 16 clock$0clk)`. Its `read` gives a word in the same cycle. The compiler adds two registers, and their names start with the name of the memory:

- `store$0rdata` takes the word of the read when the enable is true. If the enable is false, it keeps its value.
- `store$0rvalid` takes the enable.

The two fields of the response are these two registers. This explains the vectors. `data` is a register, so it shows a word one cycle late, and it holds the word when no read comes. `valid` is the enable of the cycle before.

The `write` line has one more detail. Its enable is true only when `write_enable` is true and `clock$0rst` is false. The section on the reset shows the effect.

The command `build` writes the SystemVerilog of the design:

```sh
mkdir -p out
silicon build tests/source/book/ch06/ram.si --top 'Ram()' --out out/ram
```

For a design with a memory, the command writes one more file, `out/ram.models.sv`. In `out/ram.sv`, the module `Ram` holds the two registers and one instance of the memory:

```systemverilog
  mem$$16x8_r1w1 store (
    .clk     (clock$0clk),
    .r0_addr (read_address),
    .r0_data (_store_r0_data),
    .w0_addr (write_address),
    .w0_data (write_data),
    .w0_en   (write_enable & ~clock$0rst)
  );
```

The name `mem$$16x8_r1w1` gives the configuration of the memory: 16 words of 8 bits, one read port, and one write port. `out/ram.sv` does not define this module. `out/ram.models.sv` holds its model:

```systemverilog
module mem$$16x8_r1w1(
  input        clk,
  input  [3:0] r0_addr,
  output [7:0] r0_data,
  input  [3:0] w0_addr,
  input  [7:0] w0_data,
  input        w0_en
);

  reg [15:0][7:0] reg$$mem;
  always_ff @(posedge clk) begin
    automatic logic [15:0][7:0] _GEN;
    _GEN = reg$$mem;
    _GEN[w0_addr] = w0_data;
    reg$$mem <= w0_en ? _GEN : reg$$mem;
  end // always_ff @(posedge)
  assign r0_data = reg$$mem[r0_addr];
endmodule
```

Give both files to a simulator. Together they define each module that the design instantiates. The module of an `extern module` is the one exception: neither file defines it, and you supply it ([chapter 10](10-packages.md#an-extern-module)). The build writes one model for each configuration, so two memories with the same configuration share one module. A design without a memory gets no models file.

The model is a model for simulation. A flow that uses a RAM macro leaves `out/ram.models.sv` out. It supplies a module with the name `mem$$16x8_r1w1` and the same ports, which wraps the macro.

## A read and a write of one word

The next three steps of the file read the word 3 and write it in the same cycle:

```si ch06/ram.si#same-word
// STEP in=(clock$0rst false read_address 3 read_enable true write_address 3 write_data 71 write_enable true) out=(data 90 valid false)
// STEP in=(clock$0rst false read_address 3 read_enable true write_address 0 write_data 0 write_enable false) out=(data 70 valid true)
// STEP in=(clock$0rst false read_address 0 read_enable false write_address 0 write_data 0 write_enable false) out=(data 71 valid true)
```

The first step reads the word 3 and writes 71 to it. The second step shows the response to that read: 70, the old word. The second step reads the word again, and the third step shows 71.

A read gives the word from before the clock edge, and a write changes the word at the edge. A read and a write of one word in one cycle thus give the old word. This is the rule of chapter 2 for registers: each part reads the old state, and all parts update at the same time.

In SystemVerilog, the model of the memory decides this case, and two models can differ. Silicon defines it. When a design needs the new word in that cycle, it builds a bypass: it compares the two addresses and selects the write data.

## The reset

A memory has no reset value. The last three steps of the file apply the reset with a read and a write in the same cycle:

```si ch06/ram.si#reset
// STEP in=(clock$0rst true read_address 3 read_enable true write_address 3 write_data 1 write_enable true) out=(data 71 valid false)
// STEP in=(clock$0rst false read_address 3 read_enable true write_address 0 write_data 0 write_enable false) out=(data 0 valid false)
// STEP in=(clock$0rst false read_address 0 read_enable false write_address 0 write_data 0 write_enable false) out=(data 71 valid true)
```

The reset does three things:

- It clears the response. The second step shows `data` 0 and `valid` false, although the first step had a read.
- It cancels the write of its cycle. The first step tried to write 1 to the word 3.
- It keeps each word. The third step shows that the word 3 is still 71.

A word has no defined value before its first write. `run` starts each word at 0, as it starts each register at 0. Chapter 1 gave the reason: the start is a convention of the tool, not a promise of the language. A design that needs known words writes them after the reset.

## A depth that is not a power of 2

[`depth.si`](../../tests/source/book/ch06/depth.si) has a memory with 5 words. The largest address is 4, so the address type is `UInt[3]`. The addresses 5, 6, and 7 fit that type, but they name no word. The read enable of this module is the static value `true`:

```si ch06/depth.si#five
module Five() {
    input read_address: UInt[3];
    input write_address: UInt[3];
    input write_data: UInt[8];
    input write_enable: Bool;
    output data: UInt[8];
    output valid: Bool;
    mem store: [UInt[8]; 5];
    let response = store.read_port(read_address, true);
    store.write_port(write_address, write_data, write_enable);
    data := response.data;
    valid := response.valid;
}
```

```si ch06/depth.si#steps
// STEP in=(clock$0rst true read_address 0 write_address 0 write_data 0 write_enable false) out=(data 0 valid false)
// STEP in=(clock$0rst false read_address 0 write_address 4 write_data 40 write_enable true) out=(data 0 valid false)
// STEP in=(clock$0rst false read_address 4 write_address 5 write_data 50 write_enable true) out=(data 0 valid true)
// STEP in=(clock$0rst false read_address 5 write_address 0 write_data 0 write_enable false) out=(data 40 valid true)
// STEP in=(clock$0rst false read_address 1 write_address 0 write_data 0 write_enable false) out=(data 0 valid false)
// STEP in=(clock$0rst false read_address 0 write_address 0 write_data 0 write_enable false) out=(data 0 valid true)
```

The fourth step reads the address 5. The fifth step shows its response: `data` is 0, and `valid` is false. The third step wrote 50 to the address 5, which is the address 1 without its high bit. The fifth step reads the word 1, and the last step shows 0 there. The write did not go to that word.

An address out of range thus has a defined result:

- A read gives `data` 0 and `valid` false.
- A write changes no word.

This gives `valid` its full meaning. It is true one cycle after a read with a true enable and an address below the depth. When the depth is a power of 2, each address names a word, and `valid` is only the enable of the cycle before.

## A word with fields

The type of a word can be an aggregate. [`record.si`](../../tests/source/book/ch06/record.si) keeps a struct in each word:

```si ch06/record.si#table
struct Entry {
    used: Bool,
    key: UInt[4],
    value: SInt[8],
}
module Table() {
    input index: UInt[2];
    input update: Bool;
    input entry: Entry;
    output found: Entry;
    mem entries: [Entry; 4];
    let response = entries.read_port(index, true);
    entries.write_port(index, entry, update);
    found := response.data;
}
```

`response.data` is a value of the type `Entry`, and `response.data.key` selects one field of it. The memory of the circuit still has plain words. The lines of the core IR that name the memory show them:

```sh
silicon elab tests/source/book/ch06/record.si --top 'Table()' | grep entries
```

```text
    (reg entries$0rdata (bits 13) clock$0clk (reset sync clock$0rst (const 13 0)))
    (reg entries$0rvalid (bits 1) clock$0clk (reset sync clock$0rst (const 1 0)))
    (mem entries (bits 13) 4 clock$0clk)
    (let entries$0raddr (bits 2) index)
    (let entries$0ren (bits 1) (const 1 1))
    (let response$data$key (bits 4) (extract entries$0rdata 1 4))
    (let response$data$used (bits 1) (extract entries$0rdata 0 1))
    (let response$data$value (bits 8) (extract entries$0rdata 5 8))
    (let response$valid (bits 1) entries$0rvalid)
    (next entries$0rdata (mux entries$0ren (read entries entries$0raddr) entries$0rdata))
    (next entries$0rvalid (and entries$0ren (const 1 1)))
    (write entries 0 index (concat entry$value (concat entry$key entry$used)) (and update (xor clock$0rst (const 1 1))))
```

One word has 13 bits: 1 for `used`, 4 for `key`, and 8 for `value`. The write joins the fields with `concat`, and each `extract` takes one field from the response. The first field of the struct is in the lowest bit of the word. Chapter 5 said that an aggregate is a tool of elaboration. A memory follows the same idea: the fields exist in the source, and the circuit holds bits.

```si ch06/record.si#steps
// STEP in=(clock$0rst true entry.used false entry.key 0 entry.value 0 index 0 update false) out=(found.used false found.key 0 found.value 0)
// STEP in=(clock$0rst false entry.used true entry.key 9 entry.value -5 index 2 update true) out=(found.used false found.key 0 found.value 0)
// STEP in=(clock$0rst false entry.used false entry.key 0 entry.value 0 index 2 update false) out=(found.used false found.key 0 found.value 0)
// STEP in=(clock$0rst false entry.used false entry.key 0 entry.value 0 index 1 update false) out=(found.used true found.key 9 found.value -5)
```

The second step writes an entry to the word 2 and reads that word in the same cycle. The third step thus shows the old word, which is zero. The third step reads the word again, and the last step shows the entry.

## A memory is not an array

A user who comes from SystemVerilog writes a memory as an array. This section shows five errors of a first memory, and most of them come from that habit.

**An index.** [`index.si`](../../tests/source/book/ch06/index.si) reads a word with an index:

```si ch06/index.si
// Chapter 6: a memory is not an array. An index does not read a word.
// TOP Rom()
module Rom() {
    input address: UInt[4];
    output data: UInt[8];
    mem store: [UInt[8]; 16];
    // expected-error S005 @+2
    // expected-message: `address` is a port, but an index is a static position; `store` is a memory, not an array: its one `read_port` call reads a word, `store.read_port(address, true).data`, and the word comes one cycle later
    data := store[address];
}
```

An index is a static position, as chapter 5 said, so the input `address` gives `S005`. The message names the call that reads a word, and it says that the word comes one cycle later. A literal index does not help: `store[0]` is an error with the code `S010`, because a memory has no elements. A word comes out of a memory only through the read port.

**An address of another width.** [`address_width.si`](../../tests/source/book/ch06/address_width.si) uses an address of 8 bits for 16 words:

```si ch06/address_width.si
// Chapter 6: the address has the width that the depth needs.
// TOP Ram()
module Ram() {
    input address: UInt[8];
    input write_data: UInt[8];
    input write_enable: Bool;
    output data: UInt[8];
    mem store: [UInt[8]; 16];
    // expected-error S010 @+2
    // expected-message: expected UInt[4], but the value is UInt[8]
    let response = store.read_port(address, true);
    store.write_port(address, write_data, write_enable);
    data := response.data;
}
```

SystemVerilog accepts such an address. An address above 15 then reads `X`, and a write to it has no effect. In Silicon, the address has exactly the type `UInt[4]`. To drop the high bits, write the decision down: `resize(UInt[4], address)`. A literal address gets the address type, and it must fit.

**A second read port.** [`second_read.si`](../../tests/source/book/ch06/second_read.si) reads two words in one cycle:

```si ch06/second_read.si
// Chapter 6: a memory has one read port.
// TOP Ram()
module Ram() {
    input first_address: UInt[4];
    input second_address: UInt[4];
    input write_data: UInt[8];
    input write_enable: Bool;
    output first: UInt[8];
    output second: UInt[8];
    mem store: [UInt[8]; 16];
    store.write_port(first_address, write_data, write_enable);
    first := store.read_port(first_address, true).data;
    // expected-error S018 @+2
    // expected-message: the memory `store` has a second `read_port`; the first call is at 12:14; call `read_port` once and keep its response in a `let`
    second := store.read_port(second_address, true).data;
}
```

`S018` is the code of the binding rule. A call of `read_port` is not a read of an array. It makes the one read port of the memory, as a `:=` makes the one binding of a wire. When two places need the same word, keep the response in a `let`, as the message says. When a design needs two words in one cycle, it needs two memories with the same writes.

A missing call breaks the same rule. A memory without a `read_port` call or without a `write_port` call is an error with the code `S018`. A memory that no logic writes still has its `write_port` call, with the static value `false` as the enable.

**A read in an arm.** [`read_in_arm.si`](../../tests/source/book/ch06/read_in_arm.si) reads only when `enable` is true:

```si ch06/read_in_arm.si
// Chapter 6: a read port is a part of the circuit. A hardware `if` cannot make it.
// TOP Ram()
module Ram() {
    input address: UInt[4];
    input enable: Bool;
    input write_data: UInt[8];
    input write_enable: Bool;
    output data: UInt[8];
    mem store: [UInt[8]; 16];
    store.write_port(address, write_data, write_enable);
    // expected-error S016 @+2
    // expected-message: a hardware arm has no graph effect such as `read_port`; call `read_port` before the `if` or `match`, and use its result in the arm
    data := if (enable) { store.read_port(address, true).data } else { 0 };
}
```

`S016` is the code of the effect rule. An arm of a hardware `if` holds a value. A statement that adds a part to the circuit is a graph effect, and an arm has no graph effect. A port cannot exist in some cycles and not in others. The condition belongs in the enable of the port: `store.read_port(address, enable)`. Then use the response in the arm.

**A memory without a clock.** [`combinational.si`](../../tests/source/book/ch06/combinational.si) puts a memory into a module with `domains()`:

```si ch06/combinational.si
// Chapter 6: a memory needs a clock.
// TOP Ram()
module Ram() domains() {
    input address: UInt[4];
    input write_data: UInt[8];
    input write_enable: Bool;
    output data: UInt[8];
    // expected-error S017 @+2
    // expected-message: a combinational module has no memory; remove `domains()` from the module, or move the memory to a clocked module
    mem store: [UInt[8]; 16];
    store.write_port(address, write_data, write_enable);
    data := store.read_port(address, true).data;
}
```

A write needs a clock edge, and the response is a register. `S017` is the code of the resource rule.

## A larger example

[`delay.si`](../../tests/source/book/ch06/delay.si) delays its input by `N` cycles. The delay line of chapter 3 has one register for each cycle. This one keeps its samples in a memory:

```si ch06/delay.si#delay
comptime fn bits_for(n: Nat) -> Nat {
    return if (n < 2) { 1 } else { 1 + bits_for(n / 2) };
}

module Delay(comptime N: Nat) {
    input x: UInt[8];
    output y: UInt[8];
    static_assert(N >= 2, "the delay is at least two cycles");
    let last = N - 2;
    reg position: UInt[bits_for(last)] = 0;
    position := if (position == last) { 0 } else { position +% 1 };

    mem line: [UInt[8]; N - 1];
    let old = line.read_port(position, true);
    line.write_port(position, x, true);
    y := old.data;
}
```

Read the module in four steps:

1. **The depth.** The memory has `N - 1` words. The response register of the read port gives the last cycle of the delay.
2. **The position.** The register `position` counts from 0 to `N - 2` and starts again. `bits_for(last)` is the width that the largest address needs, so `position` has the address type of the memory.
3. **One address for both ports.** In each cycle, the module reads the word at `position` and writes `x` to it. The read gives the old word, which is the sample of `N - 1` cycles before.
4. **The limit.** A delay of one cycle needs a memory with 0 words, and a depth is at least 1. The `static_assert` rejects it.

The source vectors use `Delay(4)`:

```si ch06/delay.si#steps
// STEP in=(clock$0rst true x 0) out=(y 0)
// STEP in=(clock$0rst false x 11) out=(y 0)
// STEP in=(clock$0rst false x 12) out=(y 0)
// STEP in=(clock$0rst false x 13) out=(y 0)
// STEP in=(clock$0rst false x 14) out=(y 0)
// STEP in=(clock$0rst false x 15) out=(y 11)
// STEP in=(clock$0rst false x 16) out=(y 12)
// STEP in=(clock$0rst false x 17) out=(y 13)
// STEP in=(clock$0rst false x 18) out=(y 14)
```

The second step gives the sample 11, and the sixth step shows it, 4 cycles later.

The module depends on the rule for a read and a write of one word. With a memory that gives the new word, each sample comes out after one cycle. The language defines the rule, so the delay is the same in each tool.

Compare the two delay lines. `Delay(1000)` of chapter 3 has 1000 registers of 8 bits. This module has one memory with 999 words and a counter of 10 bits. The registers of chapter 3 have a reset value, and the words of a memory have none. A reset clears the response, so the output is 0 in the first cycle after a reset. Then `N - 1` old words come out, and the first new sample follows them. The vectors above show this order: one 0 of the response, three words that `run` started at 0, and then 11.

## The errors of this chapter

| Code   | Rule                                                         | Example            |
| ------ | ------------------------------------------------------------ | ------------------ |
| `S005` | An index does not name a port, a register, or a wire         | `index.si`         |
| `S010` | The address of a memory port has the address type            | `address_width.si` |
| `S016` | An arm of a hardware `if` has no graph effect                | `read_in_arm.si`   |
| `S017` | A combinational module has no memory                         | `combinational.si` |
| `S018` | Each memory has exactly one `read_port` and one `write_port` | `second_read.si`   |

Chapter 7 gives a value a set of named cases: the `enum`, with the `match` that selects on it.
