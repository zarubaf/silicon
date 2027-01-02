# The package `rocket`

`rocket` holds modules of the Rocket core of Chipyard, ported to Silicon:

- `MulDiv`, the multiplier and divider of the core
- `RocketALU`, its integer ALU
- `BreakpointUnit`, its hardware breakpoints
- `RVCExpander`, the expander of its compressed instructions
- `PMPChecker`, its check of the physical memory protection (PMP)
- `IBuf`, its instruction buffer
- `HellaCacheArbiter`, the arbiter of its data cache
- `CSRFile`, its control and status registers
- `Rocket`, the core itself, with its pipeline and its decode
- `AMOALU`, the ALU of the atomic memory operations of its data cache
- `PMAChecker`, its check of the physical memory attributes (PMA)
- `IntXbar`, the crossbar of the interrupts of its tile
- `ScratchpadSlavePort`, the TileLink port of the scratchpad of its tile
- `TLB`, the check of each fetch, load, and store of its tile without virtual memory
- `PTW`, the page-table walker of its tile without virtual memory

The package is a directory of Silicon source ([ADR 0051](../../doc/adr/0051-a-package-is-a-directory-and-each-file-is-a-namespace.md)). Its members are [`muldiv.si`](muldiv.si) (`MulDiv`), [`alu.si`](alu.si) (`RocketALU`), [`breakpoint.si`](breakpoint.si) (`BreakpointUnit`), [`rvc.si`](rvc.si) (`RVCExpander`), [`pmp.si`](pmp.si) (`PMPChecker`), [`ibuf.si`](ibuf.si) (`IBuf`), [`hellacache.si`](hellacache.si) (the bundles of the data cache), [`arbiter.si`](arbiter.si) (`HellaCacheArbiter`), [`decode.si`](decode.si) (the decode of `Rocket`), [`csr.si`](csr.si) (`CSRFile`), [`core.si`](core.si) (`Rocket`), [`config.si`](config.si) (the configuration), and [`isa.si`](isa.si) (the widths and the encodings of the RISC-V specification). The members [`amoalu.si`](amoalu.si) (`AMOALU` and `StoreGen`), [`pma.si`](pma.si) (`PMAChecker`), [`interrupts.si`](interrupts.si) (`IntXbar`), [`scratchpad.si`](scratchpad.si) (`ScratchpadSlavePort`), [`tlb.si`](tlb.si) (`TLB`), and [`ptw.si`](ptw.si) (`PTW` and the record `DatapathPTW`) hold leaves of the tile. It uses the packages [`base`](../base/README.md), [`util`](../util/README.md), and [`tilelink`](../tilelink/README.md). Each module is a port of the algorithm of a public Chisel source of [Rocket Chip](https://github.com/chipsalliance/rocket-chip), at commit `ece7b9ad544b07df39cd13b6fd7236562a26355d`. Chipyard commit `a7946ede` pins that commit. A port keeps the registers, their names, the encodings, the steps, and the rules of its upstream file. Thus each port is a derived work, and it keeps the licenses of its upstream file:

| Module | Upstream file | License files of its header | SPDX expression |
| -- | -- | -- | -- |
| `MulDiv` | `src/main/scala/rocket/Multiplier.scala` | `LICENSE.Berkeley`, `LICENSE.SiFive` | `Apache-2.0 AND BSD-3-Clause` |
| `RocketALU` | `src/main/scala/rocket/ALU.scala` | `LICENSE.SiFive`, `LICENSE.Berkeley` | `Apache-2.0 AND BSD-3-Clause` |
| `BreakpointUnit` | `src/main/scala/rocket/Breakpoint.scala` | `LICENSE.SiFive` | `Apache-2.0` |
| `RVCExpander` | `src/main/scala/rocket/RVC.scala` | `LICENSE.SiFive` | `Apache-2.0` |
| `PMPChecker` | `src/main/scala/rocket/PMP.scala` | `LICENSE.SiFive` | `Apache-2.0` |
| `IBuf` | `src/main/scala/rocket/IBuf.scala` | `LICENSE.SiFive` | `Apache-2.0` |
| The bundles of the data cache | `src/main/scala/rocket/HellaCache.scala` | `LICENSE.SiFive`, `LICENSE.Berkeley` | `Apache-2.0 AND BSD-3-Clause` |
| `HellaCacheArbiter` | `src/main/scala/rocket/HellaCacheArbiter.scala` | `LICENSE.Berkeley`, `LICENSE.SiFive` | `Apache-2.0 AND BSD-3-Clause` |
| `CSRFile` | `src/main/scala/rocket/CSR.scala`, with the counter of `src/main/scala/util/Counters.scala` | `LICENSE.SiFive`, `LICENSE.Berkeley` | `Apache-2.0 AND BSD-3-Clause` |
| `Rocket` | `src/main/scala/rocket/RocketCore.scala` | `LICENSE.Berkeley`, `LICENSE.SiFive` | `Apache-2.0 AND BSD-3-Clause` |
| The decode of `Rocket` | `src/main/scala/rocket/IDecode.scala` | `LICENSE.SiFive`, `LICENSE.Berkeley` | `Apache-2.0 AND BSD-3-Clause` |
| The codes of the decode | `src/main/scala/rocket/Consts.scala` | `LICENSE.Berkeley` | `BSD-3-Clause` |
| `AMOALU`, and the store data of `Rocket` (`StoreGen`) | `src/main/scala/rocket/AMOALU.scala` | `LICENSE.SiFive`, `LICENSE.Berkeley` | `Apache-2.0 AND BSD-3-Clause` |
| `PMAChecker` | `src/main/scala/rocket/PMA.scala` | `LICENSE.SiFive`, `LICENSE.Berkeley` | `Apache-2.0 AND BSD-3-Clause` |
| `IntXbar` | `src/main/scala/interrupts/Xbar.scala` | `LICENSE.SiFive` | `Apache-2.0` |
| `ScratchpadSlavePort` | `src/main/scala/rocket/ScratchpadSlavePort.scala` | `LICENSE.SiFive` | `Apache-2.0` |
| `TLB` | `src/main/scala/rocket/TLB.scala` | `LICENSE.SiFive`, `LICENSE.Berkeley` | `Apache-2.0 AND BSD-3-Clause` |
| `PTW`, and the record `DatapathPTW` | `src/main/scala/rocket/PTW.scala` | `LICENSE.Berkeley`, `LICENSE.SiFive` | `Apache-2.0 AND BSD-3-Clause` |
| The encodings of the decode | `src/main/scala/rocket/Instructions.scala`, `Instructions32.scala`, and `CustomInstructions.scala` | `LICENSE.SiFive`, `LICENSE.Berkeley` | `Apache-2.0 AND BSD-3-Clause` |

Each member that holds a port has the union of the expressions in its SPDX line: `Apache-2.0 AND BSD-3-Clause`. `config.si` and `isa.si` are not ports. They are the own text of the project, and their SPDX line is `Apache-2.0`. `isa.si` holds the names of the RISC-V specification that two or more members read, for example `Privilege`. It also holds the encodings of the instruction set that the decode and the expander read. Each section of a member names its upstream file and the license of that file. [`../NOTICE`](../NOTICE) holds the two license texts.

No text of the Verilog that Chipyard generates is in this repository ([issue #673](https://github.com/zarubaf/silicon/issues/673)).

The version is 0.1.0. The contract of a module can change until the version 1.0.

## Rules of a port

A port keeps four things of its Rocket module (the Chipyard equivalence design, section 13, decision 5):

- The module border: each input and each output of the reference, with the same width.
- The port names, for example `io_req_bits_in1`. Thus `cargo xtask sec` can pair each port by its name.
- The registers: the same registers with the same widths and the same encoding. Thus a `shared` line of a register map can pair each register with its partner.
- The instance names of the children, for example `csr` in `Rocket`.

Each module of the package follows [the hardware style guide](../../doc/guide/hardware-style.md), with the gaps of the section [Open](#open). The ports and the state are records or enums, as the bundles of the Chisel source are. The map of each proof pairs each flat port and each register of the reference with a leaf of a record.

`IBuf` does not keep the registers of the reference: its registers have 53 bits, and those of the reference have 69 bits. The pair `ibuf_records` proves only the control of the buffer. Both sides use the expansion of the library: [`ibuf_flat.si`](../../tests/sec/designs/ibuf_flat.si) instantiates `r::RVCExpander`, and `IBuf` calls `expand`, the function that `r::RVCExpander` also calls.

A register of the Rocket module without a reset has no reset value in the port (`= _`).

A library module has each port that a parent of a supported configuration reads or drives with a value that is not constant. A record of a bundle that two modules share keeps each of its fields, for example `hellacache::ToHellaCache`. `firtool` removes the ports that no module reads and the inputs that the parent drives with a constant. Thus the reference can have fewer ports than the library module. The map of a proof gives each such port of the library a `tie`, `free`, `constant`, or `drop` line. The section of each module lists these lines.

Each data port of each module of the reference has a `port` line in the map of its pair. The instance of `Rocket` in the tile of the reference connects only these ports ([issue #813](https://github.com/zarubaf/silicon/issues/813)). The library does not have a port of a Chisel class that no module of `TinyRocketConfig` reads. Examples are `io_trace` and `io_cease` of `Rocket`, and `io_ill` of `RVCExpander`. Such a port comes with the first parent that reads it. Three gaps stay open:

| Gap | Ports | Issue |
| -- | -- | -- |
| The features that `TinyRocketConfig` does not have | The ports of the FPU, RoCC, the vector unit, the hypervisor, virtual memory, and the branch target buffer, and the input `dw` of RV64 | [#968](https://github.com/zarubaf/silicon/issues/968), [#1008](https://github.com/zarubaf/silicon/issues/1008), [#1007](https://github.com/zarubaf/silicon/issues/1007) |
| The second clock of `CSRFile` | `io_ungated_clock` | [#820](https://github.com/zarubaf/silicon/issues/820) |
| A comparison of the outputs that only the library has | The outputs of the `drop` lines of `Rocket` and of `HellaCacheArbiter` | [#1019](https://github.com/zarubaf/silicon/issues/1019) |

For `Rocket`, the registers "that nothing reads" and the constant inputs, for example `io_rocc_cmd_ready`, are relative to this border.

## Use

Name the package and the packages `base`, `util`, and `tilelink` in the dependency map of your design. [`../rocket.deps`](../rocket.deps) is the map that the tests use. The root imports the package and makes an instance:

```text
import rocket as r;
module Core() {
    instance m = r::MulDiv(8, 1);
}
```

## `MulDiv`

`MulDiv(MUL_UNROLL, DIV_UNROLL)` follows [the hardware style guide](../../doc/guide/hardware-style.md). Its parameters are those of `MulDivParams` of Chisel. The core passes the values of `TinyRocketConfig` from [`config.si`](config.si):

| Parameter | Chisel | Value in the core | Rule |
| -- | -- | -- | -- |
| `MUL_UNROLL` | `mulUnroll` | `config::MUL_UNROLL`, 8: thus 4 multiply steps | It divides XLEN, and a multiply has at least 2 steps |
| `DIV_UNROLL` | `divUnroll` | `config::DIV_UNROLL`, 1: thus 33 divide cycles | From 1 to XLEN |

The width of an operand is `config::XLEN`, 32. The port fixes the other options of Chisel: no early end of a multiply or a divide, and no input `dw` and no output `full_data` ([issue #813](https://github.com/zarubaf/silicon/issues/813)). A `static_assert` keeps XLEN at 32 until the input `dw` exists.

The ports:

| Port | Type | Meaning |
| -- | -- | -- |
| `req` | `b::Valid[MultiplierReq]` (in) | The request: `func` (`fn` in Chisel), `in1`, `in2`, and `tag` |
| `req_ready` | `Bool` (out) | The unit is ready only when it has no operation |
| `kill` | `Bool` (in) | Stops the operation, and the unit becomes ready |
| `resp` | `b::Valid[MultiplierResp]` (out) | The response: `data` and the `tag` of the request. It stays until `resp_ready` is true |
| `resp_ready` | `Bool` (in) | The ready of the response |

The tag is an `isa::RegisterIndex`, because the core tags a request with its destination register. The operations have the numbers of the Rocket ALU, and the unit reads only the bits 0 to 2 of `func`:

| `func` bits 0 to 2 | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 |
| -- | -- | -- | -- | -- | -- | -- | -- | -- |
| Operation | `MUL` | `MULH` | `MULHSU` | `MULHU` | `DIV` | `DIVU` | `REM` | `REMU` |

The results are the results of the RISC-V `M` extension. A divide by zero gives all ones, and a remainder by zero gives the dividend. The signed divide of the most negative value by -1 gives the dividend, and its remainder is 0.

The response of a multiply is valid `XLEN / MUL_UNROLL + 1` cycles after the request: 5 cycles in the core. The response of a divide is valid `XLEN / DIV_UNROLL + 2` cycles after the request: 34 cycles in the core. A negative operand of a signed divide adds one cycle, and a negative result adds one more cycle.

The registers are those of the Chisel module, with their names in snake_case, their widths, and the encoding of `state`. The register `state` resets to the state `Ready`. The other seven registers have no reset value, as in the Rocket module, so they are the fields of one register `work` of the record `Work`. `req_tag` holds the tag, the one field of the Chisel register `req` that the unit reads. Thus `resp.data` shows a free start value until the first operation.

## `RocketALU`

`RocketALU` has the configuration of `TinyRocketConfig`: words of `config::XLEN` = 32 bits, and none of the extensions `Zbb`, `Zbs`, and `Zicond`. It has no register. The Chisel input `dw` (the word width) is not a port, because the reference has no such port at 32 bits. A `static_assert` stops another XLEN, because the word operations of RV64 are not ported.

| Port | Direction | Type | Meaning |
| -- | -- | -- | -- |
| `func` | In | `ALUFn` | The function, `fn` in Chisel, which is a keyword here |
| `in1`, `in2` | In | `config::XWord` | The operands |
| `out` | Out | `config::XWord` | The result |
| `adder_out` | Out | `config::XWord` | `in1 + in2`, or `in1 - in2` for a function that subtracts |
| `cmp_out` | Out | `Bool` | The result of a compare for a branch |

The enum `ALUFn` holds the functions with the codes of the Chisel object `ALU` as its tags. It is the one definition of the codes: the column `alu_fn` of the decode has this type, and each row of the decode names a variant. The multiplier and the divider read the same column. The shift count is the low `log2(XLEN)` bits of `in2`.

| Code | Variant | `out` |
| -- | -- | -- |
| 0 | `Add` | `in1 + in2` |
| 1 | `Sl` | `in1` shifted left |
| 4 | `Xor` | The XOR of the operands |
| 5 | `Sr` | `in1` shifted right, with zeros |
| 6 | `Or` | The OR of the operands |
| 7 | `And` | The AND of the operands |
| 10 | `Sub` | `in1 - in2` |
| 11 | `Sra` | `in1` shifted right, with copies of the sign bit |
| 12, 13 | `Slt`, `Sge` | 1 when `in1 < in2` as signed values, else 0 |
| 14, 15 | `Sltu`, `Sgeu` | 1 when `in1 < in2` as unsigned values, else 0 |
| 19 | `Bext` | `in1` shifted right, with zeros. Without `Zbs`, the Chisel source gives no mask |
| 24, 25, 26 | `Andn`, `Orn`, `Xnor` | The AND, the OR, and the XOR of `in1` and the inverse of `in2` |
| Each other code |  | 0 |

The encoding gives three bits of a code a meaning, and the ALU reads them for each code, also for a code with no variant. The bit 3 marks a function that reads the inverse of `in2`: `SUB` and the compares of the order, for which the adder subtracts, and `ANDN`, `ORN`, and `XNOR`. In a shift, the same bit makes the right shift arithmetic (`SRA`). The bit 1 marks an unsigned compare, and the bit 0 inverts the compare. `cmp_out` is the equality of the operands when the bit 3 is clear, and the less-than when it is set. Thus the codes 2, 3, and 12 to 15 give the branch conditions `BEQ`, `BNE`, `BLT`, `BGE`, `BLTU`, and `BGEU`. For `Sge` and `Sgeu`, `out` gives the less-than, not its inverse, as the Chisel source does.

## `BreakpointUnit`

`BreakpointUnit(N)` has `N` breakpoints, as the Chisel class `BreakpointUnit(n)`. The core uses `BreakpointUnit(config::BREAKPOINTS)`, one breakpoint in `TinyRocketConfig`. The module has one action bit, and no context match. It has no register. The hart has machine mode only, and no breakpoint chains, so the CSR file drives the bits `m`, `h`, `s`, `u`, and `chain` with constants. The reference has no port for them, for the privilege level, the context, and the outputs `bpwatch`. Thus the records have none of them.

| Port | Direction | Type | Meaning |
| -- | -- | -- | -- |
| `status_debug` | In | `Bool` | The hart is in debug mode, the field `debug` of `io.status` |
| `bp` | In | `[Breakpoint; N]` | The breakpoints, `io.bp` |
| `pc`, `ea` | In | `config::XWord` | The fetch address and the address of the load or the store |
| `xcpt` | Out | `BreakpointHits` | A breakpoint exception on a fetch, a load, or a store, `xcpt_if`, `xcpt_ld`, and `xcpt_st` |
| `debug` | Out | `BreakpointHits` | An entry into debug mode on a fetch, a load, or a store, `debug_if`, `debug_ld`, and `debug_st` |

| Record | Fields | Chisel |
| -- | -- | -- |
| `Breakpoint` | `control: BreakpointControl`, `address: config::XWord` | `BP` |
| `BreakpointControl` | `dmode`, `action: BreakpointAction`, `tmatch: AddressMatch`, `x`, `w`, `r` | `BPControl` |
| `BreakpointHits` | `fetch`, `load`, `store` | The suffixes `_if`, `_ld`, and `_st`. `if` is a keyword |

`BreakpointAction` has the variants `Exception` (0) and `DebugMode` (1). `x`, `w`, and `r` enable a fetch, a store, and a load. `dmode` marks a breakpoint that only debug mode can write. The CSR file reads it, and the unit does not.

| `AddressMatch` | An address `a` matches when |
| -- | -- |
| `Equal` (0) | `a` is equal to the address of the breakpoint |
| `Napot` (1) | `a` is in the naturally aligned range of the address (NAPOT). Each 1 bit at the low end of the address doubles the range, up to `MASK_MAX` = 4 bits or 16 bytes, `maskMax` of the Chisel class |
| `AtLeast` (2) | `a` is at or above the address |
| `Below` (3) | `a` is below the address |

A breakpoint fires when the hart is not in debug mode, its control enables the kind of the access, and the address matches. A fetch compares `pc`, and a load or a store compares `ea`. The action selects the output: `xcpt` for `Exception`, `debug` for `DebugMode`. For each kind of access, a later breakpoint that fires decides over an earlier one, as the later `when` of the Chisel loop does.

## `RVCExpander`

`RVCExpander` has the configuration of `TinyRocketConfig`: RV32 with the extension `C`. It has no register. C.MV expands to an ADD, as the Chisel parameter `useAddiForMv` is false. The reference has no port for the illegal flag `io_ill` and the field `io_out_rs3`. Thus the port has none of them.

| Port | Direction | Type | Chisel | Meaning |
| -- | -- | -- | -- | -- |
| `raw` | In | `isa::InstructionWord` | `io_in` | An instruction. A compressed instruction is in the low 16 bits. `in` is a keyword |
| `out` | Out | `ExpandedInstruction` | `io_out` | The 32-bit instruction `bits` and the register fields `rd`, `rs1`, `rs2`, see below |
| `rvc` | Out | `Bool` | `io_rvc` | 1 for a compressed instruction: the bits 1 and 0 of `raw` are not both 1 |

The module calls `expand` and `is_compressed`, and `IBuf` calls them too. `expand` decodes the code with one `match` on `funct3` and the quadrant, as the opcode map of the specification does. One function for each format gives each immediate, and the encoders of the base formats in `isa.si` build the 32-bit form.

A 32-bit instruction passes through, with the fields of its bits 11 to 7, 19 to 15, and 24 to 20. A compressed instruction expands to its 32-bit form, and the high 16 bits of `raw` have no effect. A reserved code expands to a 32-bit code that is no instruction of RV32IMAC:

| Compressed code | Expansion |
| -- | -- |
| C.ADDI4SPN with a zero immediate, also the halfword 0 | ADDI with the opcode `0x1F` |
| The quadrant 0 with `funct3` 4 | The form of C.SW with the opcode `0x3F` |
| C.ADDI16SP with a zero immediate | ADDI with the opcode `0x1F` |
| C.LUI with a zero immediate | LUI with the opcode `0x3F` |
| C.LWSP with `rd` 0 | LW with the opcode `0x1F` |
| C.JR with `rs1` 0 | The word `0x0000001F` |
| C.SRLI, C.SRAI, and C.SLLI with the bit 5 of the shift count | The shift with the bit 25 set |
| C.SUBW, C.ADDW, and the two codes after them | An operation with the opcode `0x3B` |

C.LUI with `rd` 0 and an immediate that is not zero writes no register. It expands as C.ADDI16SP of the same bits, an ADDI to `x0`.

`out.rd`, `out.rs1`, and `out.rs2` give the registers that the instruction uses. A field that the instruction does not use shows a field of the compressed code, as in the Chisel source. Here `rs1'` and `rs2'` are the registers `x8` to `x15` of the bits 9 to 7 and 4 to 2:

| Quadrant | `out.rd` | `out.rs1` | `out.rs2` |
| -- | -- | -- | -- |
| 0 | `rs2'` | `rs1'`, and `x2` for C.ADDI4SPN | `rs2'` |
| 1 | The bits 11 to 7. `x1` for C.JAL, `rs1'` for the arithmetic group and C.BEQZ, `x0` for C.J and C.BNEZ | The bits 11 to 7. `x0` for C.LI, `rs1'` for the arithmetic group, C.J, C.BEQZ, and C.BNEZ | `rs2'`, and `x0` for C.BEQZ and C.BNEZ |
| 2 | The bits 11 to 7. `x0` for C.JR, `x1` for C.JALR and C.EBREAK | `x2` for the loads and stores of the stack, `x0` for C.MV, else the bits 11 to 7 | The bits 6 to 2 |

## `PMPChecker`

`PMPChecker(N)` has `N` PMP entries. The users write `PMPChecker(config::PMP_ENTRIES)`, 8 entries in `TinyRocketConfig`. The reference has one copy of it, `PMPChecker_s2`, and both the instruction TLB and the data TLB use it. It has no register.

| Parameter | Value |
| -- | -- |
| PMP entries | `N`, and `config::PMP_ENTRIES` = 8 in the reference |
| Granularity | `config::PMP_GRANULARITY` = 4 bytes, so NA4 is a valid mode |
| Physical address | `config::PADDR_BITS` = 32 bits |
| Largest access | `config::XLEN / 8` = 4 bytes |

| Port | Direction | Type | Meaning |
| -- | -- | -- | -- |
| `prv` | In | `isa::Privilege` | The privilege mode of the access, `io_prv` |
| `pmp` | In | `[PMP; N]` | The PMP entries, `io_pmp` |
| `addr` | In | `config::PAddr` | The physical address of the access, `io_addr` |
| `allowed` | Out | `PMPPermissions` | The access may read, write, or execute: `io_r`, `io_w`, and `io_x` |

| Record | Fields | Chisel |
| -- | -- | -- |
| `PMP` | `cfg: PMPConfig`, `addr`, `mask` | `PMP` |
| `PMPConfig` | `l`, `a: PMPAddressMatch`, `x`, `w`, `r` | `PMPConfig`, without the reserved bits |
| `PMPPermissions` | `r`, `w`, `x` | The outputs `r`, `w`, and `x` |

`addr` of an entry is `pmpaddr`: the bits of an address from the bit `ADDRESS_SHIFT` = 2 up. The specification fixes this shift. `mask` is the mask of a NA4 or NAPOT region: a 1 for each address bit inside the region. The CSR file computes it from `pmpaddr`, and the checker trusts it.

The Chisel class has an input for the size of the access. The reference has no such port. Each region starts and ends at a multiple of the granularity, and an access is not larger than the granularity. Thus an aligned access is in one region or in none, and the size has no effect. A `static_assert` stops a configuration with a larger access.

The entry with the lowest index that matches the address gives the permissions:

| `PMPAddressMatch` | An address `y` matches entry `i` when |
| -- | -- |
| `Off` (0) | Never |
| `Tor` (1) | `4 * pmpaddr(i-1) <= y < 4 * pmpaddr(i)`, with the lower bound 0 for the entry 0 |
| `Na4` (2), `Napot` (3) | `y` equals `4 * pmpaddr(i)` in each bit that the mask does not cover |

Machine mode may do each access that an entry without the lock bit L matches. A locked entry also binds machine mode. When no entry matches, machine mode may do each access, and the other modes may do none.

The Chisel source departs from the RISC-V privileged specification in one place. The specification reserves the privilege 2, `Reserved` in `isa::Privilege`. The checker takes it as machine mode, because it compares the privilege with the supervisor mode.

The checker gives the permission bits as they come, also the reserved value of W without R.

## `IBuf`

`IBuf` is the instruction buffer of the Chisel source with the configuration of `TinyRocketConfig`. A fetch word of 32 bits has two parcels of 16 bits. The core takes one instruction in each cycle, and the front end has no branch target buffer. The expansion of a compressed instruction is the function `expand`, which `RVCExpander` also uses. The reference has no port for the BTB fields of the fetch response, the output `io_btb_resp`, the mask, and the field `rs3`. Thus the records have none of them.

The records of the interface have the names of the Chisel bundles:

| Record | Fields |
| -- | -- |
| `FrontendExceptions` | `pf`, `gf`, `ae`: a page fault, a guest page fault, and an access fault of the fetch. The Chisel bundle holds each flag in a field `inst` |
| `FrontendResp` | `pc`, `data`, `xcpt`, `replay`: the address of the first parcel, the fetch word, its exceptions, and the flag that the front end must fetch the word again |
| `ExpandedInstruction` | `bits`, `rd`, `rs1`, `rs2`: the 32-bit form and the register fields |
| `Instruction` | `xcpt0`, `xcpt1`, `replay`, `rvc`, `inst`, `raw`: the exceptions of the first and the second parcel, the replay flag, the compressed flag, the expanded form, and the instruction before the expansion |

| Port | Direction | Type | Meaning |
| -- | -- | -- | -- |
| `imem`, `imem_ready` | In, out | `b::Valid[FrontendResp]`, `Bool` | The fetch response channel. The buffer takes a word only when at most one parcel of it is left after this cycle |
| `kill` | In | `Bool` | Empties the buffer |
| `pc` | Out | `UInt[32]` | The address of the instruction |
| `inst`, `inst_ready` | Out, in | `b::Valid[Instruction]`, `Bool` | The instruction channel to the decode stage |

The buffer keeps at most one parcel, the upper parcel of a fetch word. It keeps that parcel when the decode stage is ready and takes each other parcel of the word. Thus it also keeps the only parcel of a fetch to the upper parcel when the core takes nothing. An instruction of 32 bits that starts at the upper parcel waits for the next word. The registers have the Chisel names:

| Register | Type | Reset | Meaning |
| -- | -- | -- | -- |
| `buf_valid` | `Bool` | `false` | The buffer keeps a parcel. The Chisel register `nBufValid` is a count, here 0 or 1 |
| `buf` | `Parcel`: `pc`, `data`, `xcpt`, `replay` | None | The parcel in the buffer with its address, its 16 bits, its fetch exceptions, and its replay flag |

The reference keeps the parcel in the low half of a register of 32 bits, and no logic reads the high half. The register `buf.data` has 16 bits.

The Chisel source is general in the number of parcels of a fetch word. The port has the logic of two parcels only. The parcel in the buffer is always the upper one.

A replayed parcel in the buffer goes to the core as an instruction. This is also true for the first half of an instruction of 32 bits with no second half. The replay flag then tells the core to fetch again. The buffer has no rule of the RISC-V specification, so it has no departure from it.

## `HellaCacheArbiter`

`HellaCacheArbiter(N)` is the arbiter of `N` requestors of the data cache, as the Chisel class with its parameter `n`. `TinyRocketConfig` has two: the core is the requestor 0, and the scratchpad port of the tile is the requestor 1. The module has the full interface of the Chisel class, with the bundles of `HellaCacheIO` as records.

The records are in the member `hellacache.si`, because the `dmem` port of `Rocket` has the same bundles. `hellacache.si` derives the widths of their fields from the values of [`config.si`](config.si): the data, the physical address, and the cache tag `DCacheTag`. A cache tag holds the tag of the core and the index of the requestor. The configuration has no virtual memory and no separate uncached response.

`HellaCacheIO` has fields in both directions, and the language has no type for such a bundle yet ([issue #785](https://github.com/zarubaf/silicon/issues/785)). Thus each bundle is two records:

| Record | Driver | Fields |
| -- | -- | -- |
| `ToHellaCache` | The requestor | `req` (a `b::Valid[HellaCacheReq]`), `s1_kill`, `s1_data` (a `HellaCacheWriteData`), `s2_kill`, `keep_clock_enabled` |
| `FromHellaCache` | The cache | `req_ready`, `s2_nack`, `s2_nack_cause_raw`, `s2_uncached`, `s2_paddr`, `resp` (a `b::Valid[HellaCacheResp]`), `replay_next`, `s2_xcpt` (a `HellaCacheExceptions`), `s2_gpa`, `s2_gpa_is_pte`, `ordered`, `store_pending`, `perf` (a `HellaCachePerfEvents`), `clock_enabled` |

The ports are `requestor` and `requestor_back`, arrays of records, and `cache` and `cache_back`. The Chisel name of the cache side is `mem`, which is a keyword of Silicon. The fields of `HellaCachePerfEvents` are in snake_case, for example `tlb_miss`.

The rules:

- A requestor with a lower index wins. This is `util::priority_arbiter`. A requestor is ready only when the cache is ready and no requestor with a lower index requests.
- The cache tag is the tag of the requestor with the index of the requestor in the low bits. The tag of the requestor loses as many top bits.
- The registers `s1_id` and `s2_id` hold the requestor of the request of one and two cycles ago. The kill and the data of stage 1 come from the requestor of `s1_id`. The kill of stage 2 comes from the requestor of `s2_id`, and the nack of stage 2 goes to it.
- A response goes to the requestor of the low bits of its tag. Each requestor gets the tag without these bits.
- `keep_clock_enabled` of the cache is true when it is true for a requestor.
- Each requestor gets the other signals of the cache.
- A requestor keeps the low `DCACHE_TAG_BITS - index_width(N)` bits of its tag. The index must leave a bit of the tag, else a `static_assert` fails.
- With one requestor, the requestor connects to the cache with no arbiter and no register, as in the Chisel source.

The two registers have no reset, as in the reference. The module reads no reset, and the reference has no reset input.

The reference has fewer ports. The proof wrapper `Arbiter()` of `HellaCacheArbiter(2)` ties these inputs as the parent of the reference does:

| Input | Core (requestor 0) | Scratchpad port (requestor 1) |
| -- | -- | -- |
| `req_bits_tag` | The input | 0 |
| `req_bits_signed`, `req_bits_dv` | The inputs | 0 |
| `req_bits_dprv` | 3 | 0 |
| `req_bits_no_xcpt` | 0 | 1 |
| `s1_data_mask` | 0 | The input |

The wrapper ties each other input that the reference does not have to 0. Such an input reaches no output of the reference, and the proof confirms this.

## `CSRFile`

The port has one clock. The Chisel module has two: `clock`, and `io_ungated_clock` for three registers, `reg_wfi` and the two halves of the counter `cycle`. The proof holds where the two clocks of the reference are one clock. `Rocket` of `TinyRocketConfig` connects them so, and so do `RocketConfig` and `DualRocketConfig`. A configuration with clock gating stops `clock` in WFI. Its `cycle` then counts on the ungated clock, and `reg_wfi` wakes the core. The port cannot do this, because it has no second clock ([issue #820](https://github.com/zarubaf/silicon/issues/820)).

`CSRFile` has the configuration of `TinyRocketConfig`. The module reads each value that has a name in [`config.si`](config.si):

| Parameter | Value | Name in `config.si` |
| -- | -- | -- |
| Word width | 32 bits | `XLEN` |
| Extensions | I, M, A, C, and the custom extension X | `USE_MULDIV`, `USE_ATOMICS`, `USE_COMPRESSED`, `CUSTOM_ISA_EXTENSION` |
| Privilege modes | Machine mode and debug mode. No supervisor mode, no user mode, and no hypervisor | None |
| Extensions F, V, and RoCC | None | None |
| Breakpoints | 1 | `BREAKPOINTS` |
| PMP entries | 8, with a granularity of 4 bytes | `PMP_ENTRIES`, `PMP_GRANULARITY` |
| Performance counters | None. The counters `cycle` and `instret` have 64 bits | None |
| Custom CSRs | 0x7C1 (chicken bits, only the bit 3 is writable), `marchid` (1), `mvendorid` (0), and `mimpid` (0x20181004) | None |
| Hart ID | 1 bit | `HART_ID_BITS` |
| Debug ROM | The entry at 0x800, and the exception vector at 0x808 | `DEBUG_ENTRY`, `DEBUG_EXCEPTION` |
| `mtvec` at reset | 0 | `MTVEC_INIT` |
| Lanes | 1 decode lane and 1 retire lane | `DECODE_WIDTH`, `RETIRE_WIDTH` |

The port does not cover each value. A `static_assert` of the module rejects an XLEN other than 32. It also rejects a number of breakpoints or of retire lanes other than 1, and a PMP granularity other than 4 bytes. The number of PMP entries must be a multiple of 4, and at most 16. Only `misa` reads the extension flags, so the module also rejects a false flag ([issue #966](https://github.com/zarubaf/silicon/issues/966)). Each value is a constant of the package, so no vector test runs at another value ([issue #968](https://github.com/zarubaf/silicon/issues/968)).

The module has the interface of the Chisel class for these parameters, as records. It does not have the 21 output leaves that hold one fixed value in this configuration ([issue #955](https://github.com/zarubaf/silicon/issues/955), step 2). These are the fields of `io.bp` that `Breakpoint` does not hold, which are the rest of `BPControl` and the bundle `TExtra`, and the field `res` of each PMP entry. `tdata1` and `pmpcfg` read these constants. The groups of ports:

| Ports | Meaning |
| -- | -- |
| `rw: CSRAccess`, `rw_rdata`, `rw_stall` | A command, an address, write data, and read data, `io.rw` upstream. The command `Write` (5) writes, `Set` (6) sets bits, and `Clear` (7) clears bits. `System` (4) is a system instruction with its code in the address |
| `decode_inst`, `decode: [CSRDecode; 1]` | The checks of a CSR instruction in the decode stage |
| `exception: b::Valid[CoreException]`, `pc` | An exception of the core with its cause, its value, and `gva`, and its PC |
| `evec`, `eret`, `trap_return` | The target of a trap or a return, and the flags of a trap or a return of a system instruction |
| `interrupts: CoreInterrupts`, `interrupt: b::Valid[XWord]` | The interrupt lines, and the interrupt that the core takes next with its cause |
| `retire`, `time`, `inhibit_cycle`, `csrw_counter` | The counters |
| `single_step`, `status: MStatus` | The step of debug mode, and the bundle of `mstatus` with the debug, WFI, and CEASE flags |
| `csr_stall` | WFI or CEASE stops the core |
| `bp: [Breakpoint; 1]`, `pmp: [PMP; 8]` | The breakpoint and the PMP entries for the checkers, with the records of `breakpoint.si` and `pmp.si` |
| `custom_csrs: [CustomCSR; 4]`, `custom_csrs_back: [CustomCSRRequest; 4]` | The custom CSRs, their reads and writes, and a write from outside |
| `inst`, `trace: [TracedInstruction; 1]` | The trace of the instruction that retires or traps |
| `gstatus`, `hstatus`, `ptbr`, `hgatp`, `vsatp`, `fcsr_rm`, `fcsr_flags`, `fiom`, `htval`, `mhtinst_read_pseudo`, `rocc_interrupt` | The other ports of the Chisel class. They are constants or unused in this configuration |

The rules of the CSRs:

- **`mstatus`.** A write changes MIE and MPIE. A trap to machine mode puts MIE into MPIE and clears MIE. MRET puts MPIE into MIE and sets MPIE. MPP is always 3.
- **`misa`.** A write changes only A, C, and M. A write that clears C has no effect while the bit 1 of `io_pc` is set.
- **`mie` and `mip`.** Only MSI, MTI, and MEI exist. `mip` shows the three lines.
- **`mtvec`.** The bit 0 sets the vectored mode. The base then has 128-byte alignment. An interrupt with a cause below 32 goes to the base plus 4 times its cause.
- **`mepc` and `dpc`.** The bit 0 is 0. Without C in `misa`, a read gives 0 in the bit 1 too.
- **`mcause`.** A write keeps the bits 31 and 3 to 0.
- **Interrupts.** The priority is the debug halt request, MEI, MSI, and MTI. `mie` enables each line, and `mstatus.MIE` enables them together. A halt request ignores both.
- **Debug mode.** A single step, a halt request, a trigger (the cause 14 of an exception), and EBREAK with `dcsr.ebreakm` enter debug mode. `dcsr.cause` is then 4, 3, 2, or 1. In debug mode, a trap goes to 0x808, except EBREAK, which goes to 0x800. DRET leaves debug mode. The debug CSRs are illegal outside debug mode.
- **The breakpoint.** Only debug mode can set `dmode`. With `dmode`, only debug mode can write the breakpoint, and only then can `action` enter debug mode.
- **PMP.** A locked entry keeps its configuration and its address. A locked TOR entry also keeps the address of the entry before it. A write cannot make an entry writable but not readable.
- **Counters.** `cycle` counts each cycle without a stall of WFI or CEASE. `instret` counts each retired instruction. The bits 0 and 2 of `mcountinhibit` stop them. A write of a counter wins over its count in the same cycle.
- **WFI.** WFI stops the core until an interrupt is pending in `mie`, also when `mstatus.MIE` is clear. A halt request and an exception also wake it.
- **CEASE.** CEASE stops the core and each interrupt until the next reset.

The reference has 84 registers with 795 bits. The port keeps the same 84 registers as the fields of one record register, `state`. Its reset value gives `_` to each part without a reset ([ADR 0056](../../doc/adr/0056-a-record-register-can-leave-a-part-without-a-reset.md)), as in the reference. A field has the upstream name of its register. Each leaf of a field is one register of the reference:

| Port field | Reference registers |
| -- | -- |
| `state.reg_mstatus` | `reg_mstatus_v`, `mpv`, `gva`, `mpp`, `mpie`, `mie` |
| `state.reg_dcsr` | `reg_dcsr_ebreakm`, `cause`, `v`, `step` |
| `state.reg_bp[0]` | `reg_bp_0_control_dmode`, `action`, `x`, `w`, `r`, `tmatch`, and `reg_bp_0_address` |
| `state.reg_pmp[N]` | `reg_pmp_N_cfg_l`, `_a`, `_x`, `_w`, `_r`, and `reg_pmp_N_addr` |
| `state.reg_instret`, `state.reg_cycle` | `small_0` and `large_0`, `small_1` and `large_1` |
| `state.reg_custom` | `reg_custom_0` |
| `state.reg_cease` | `io_status_cease_r` |
| `state.reg_single_stepped` | `reg_singleStepped` |
| Each other field | The register with the same name |

The fields without a reset are `reg_dpc`, `reg_dscratch0`, `reg_single_stepped`, `reg_mie`, `reg_mepc`, `reg_mtval`, and `reg_mscratch`. In `reg_bp`, `tmatch` and `address` have no reset. In `reg_pmp`, `x`, `w`, `r`, and `addr` have no reset.

The port departs from the Chisel module in these points:

- **One clock.** The Chisel module has a second clock, `io_ungated_clock`, for `reg_wfi` and `cycle`. A register of one domain of a Silicon module cannot read a value of another domain. These registers read values of the core clock. Thus the port has one clock and no input `io_ungated_clock` (see the top of this section).
- **Free registers.** In this configuration, nothing writes some registers of the Chisel source. An example is the status of the virtual supervisor mode (`gstatus`). The port gives 0 for each such field. The reference has no such output, so the proof does not check this choice. `firtool` gives 0 for such fields where the reference shows them, for example the context fields of `tdata3`. The registers that no output reads are not in the port, for example the FPU flags.
- **The decode of an address.** The Chisel source decodes a CSR address with a table in which each address that names no CSR is free. Its minimizer merges some CSRs with such neighbors. The merges of the port are facts that we read from the netlist of the reference, and the proof checks them. For example, the custom CSR 0x7C1 answers each address from 0x7C0 to 0x7FF. The return MRET is each code from 0x300 to 0x303 and from 0x400 to 0x7FF. The check `decode[0].system_illegal` of DRET reads only the bits 31 to 20 of the instruction. Thus it also holds for a CSR instruction of the address 0x7B0. The core reads only legal addresses, and it reads that check only for a system instruction. Thus the merges have no effect on a legal program.
- **The write of a custom CSR.** `custom_csrs[N].ren` compares the address exactly, and `custom_csrs[N].wen` uses the decode of the read mux, as the Chisel source does. `mvendorid` reads 0, so no output of the reference shows its decode. Each cover of the reference widens its CSR from the bit 0 up to the first bit that reaches another CSR. With that rule, a write of 0xF10 or 0xF11 sets `custom_csrs[2].wen`.

The Chisel source departs from the privileged specification 1.12 in two more points, and the port keeps them:

- **No `mstatush`.** RV32 needs the CSR `mstatush` at 0x310. The Chisel source has no such CSR, so `decode[0].read_illegal` is 1 for it.
- **SRET.** The minimized decode of the system instructions reads SRET (0x102) as WFI. Thus `decode[0].system_illegal` is 0 for SRET. The decoder of the core rejects SRET without supervisor mode, so the CSR file does not see it.

The proof wrapper `tests/sec/designs/csr.si` has the ports of the reference. The parent of the reference drives `io_customCSRs_N_stall`, `_set`, and `_sdata` with a value that it does not care about. `firtool` folded that value to 0. The wrapper ties these inputs to 0. It ties `io_htval`, `io_mhtinst_read_pseudo`, `io_fcsr_flags_valid`, `io_fcsr_flags_bits`, and `io_rocc_interrupt` to 0, because they reach no output of the port. The reference side is the reference with its two clocks tied to one clock, as `Rocket` connects them.

The outputs of the port fall in three groups:

| Group | Outputs | Checked by |
| -- | -- | -- |
| The reference has the output | The 87 outputs of the proof wrapper | The proof, and the vectors of `csr.si` and `csr_trap.si` |
| The reference has no such output, and the output has logic | The fields `mie`, `mpie`, `mpp`, `cease`, `prv`, `dprv`, `mpv`, and `gva` of `status`, `dmode` of `bp`, the fields `priv`, `cause`, `tval`, and `interrupt` of `trace`, `trap_return`, `rw_stall`, `csrw_counter`, and the fields `ren`, `wen`, and `wdata` of `custom_csrs` | A vector only: `csr_ports.si`, and `csr.si` for `io_csrw_counter` |
| Constant in this configuration | The other fields of `status`. Each field of `gstatus`, `hstatus`, `ptbr`, `hgatp`, and `vsatp`. `fcsr_rm`, `fiom`, and the fields of `decode` for F, V, and RoCC. The values of the custom CSRs 1 to 3 | The `constant` lines of the pairs `csr` and `csr_core` in each step, and the vectors of `csr_constants.si` |

## `Rocket`

`Rocket` is the core of the tile. It has the configuration of `TinyRocketConfig`. The table names the value of [`config.si`](config.si) for each parameter that has one:

| Parameter | Value | Name in `config.si` |
| -- | -- | -- |
| Instruction set | RV32IMAC with the custom extension X (CEASE) | `XLEN`, `USE_MULDIV`, `USE_ATOMICS`, `USE_COMPRESSED`, `CUSTOM_ISA_EXTENSION` |
| Extensions F, D, V, RoCC, and the hypervisor | None | None |
| Privilege modes | Machine mode and debug mode. No supervisor mode, no user mode, and no virtual memory | None |
| Physical address | 32 bits, the width of the ALU sum | `PADDR_BITS` |
| Tag of a request to the data cache | 6 bits: the layout record `CoreTag` | `CORE_TAG_BITS` |
| Breakpoints and PMP entries | 1 and 8, as in `CSRFile` | `BREAKPOINTS`, `PMP_ENTRIES` |
| Lanes | 1 decode lane and 1 retire lane | `DECODE_WIDTH`, `RETIRE_WIDTH` |
| Hart ID | 1 bit | `HART_ID_BITS` |
| Pause of a FENCE with no successor | It ends at the latest when the low 5 bits of `time` are 0 | `LG_PAUSE_CYCLES` |
| `fastLoadWord`, `fastLoadByte` | True, false: a load of a word goes to the bypass from the data cache in its stage 2 | None |
| `mulDiv` | `MulDiv` with 8 multiplier bits in each step, 1 quotient bit in each step, and no early end | `MUL_UNROLL`, `DIV_UNROLL` |
| Branch prediction | No branch target buffer | None |
| Clock gate | None. The gated clock of the Chisel source is the clock | None |
| Trace and checks of the Chisel source | The commit log, the `coreMonitorBundle`, the covers, and the assertions are not in the port | None |

The port does not cover each value. A `static_assert` of `Rocket` rejects a decode width other than 1 and an `LG_PAUSE_CYCLES` outside 1 to XLEN. It also rejects a `PADDR_BITS` other than XLEN. The layout of `CoreTag` rejects a `CORE_TAG_BITS` other than 6. Without these guards, such a value stops the build at a line that uses it, with a message that does not name the option. The children reject an XLEN other than 32, a count of breakpoints or of retire lanes other than 1, and a false extension flag. The decode rows of A and M and the instance of `MulDiv` do not read the extension flags ([issue #966](https://github.com/zarubaf/silicon/issues/966)). Each value is a constant of the package, so no vector test runs at another value ([issue #968](https://github.com/zarubaf/silicon/issues/968)).

`decode(inst)` gives the control signals of a 32-bit instruction, the Chisel bundle `IntCtrlSigs`. The table has the rows of the Chisel tables of this configuration:

| Chisel table | Instructions |
| -- | -- |
| `IDecode` | The branches, JAL, JALR, AUIPC, LUI, the loads and the stores, the operations of RV32I, FENCE, ECALL, EBREAK, MRET, WFI, and the CSR instructions |
| `I32Decode` | SLLI, SRLI, and SRAI with a shift count of 5 bits |
| `MDecode` | The multiplies and the divides. The core has no pipelined multiplier, so `MulDiv` computes each of them (`div` is 1, `mul` is 0) |
| `ADecode` | The AMOs, LR.W, and SC.W |
| `DebugDecode`, `CeaseDecode` | DRET and CEASE |
| `FenceIDecode` | FENCE.I. The data cache is a scratchpad, so FENCE.I does not flush it |

The columns of the rows are the columns of the Chisel table. Each column with a code has an enum, with the upstream codes as its tags: `ALU1Sel`, `ALU2Sel`, and `ImmSel` of `decode.si`, `ALUFn` of `alu.si`, `MemoryCommand` of `hellacache.si`, and `CSRCommand` of `csr.si`. Each class of instruction has a base record, for example `BRANCH`, `LOAD`, and `R_OP`. The bases are in the order in which the Chisel tables first use them. Each row is a record literal with the base of its class, and it names only the columns in which it differs from that base. The encoding of a row uses the names of the opcodes and of the function codes of `isa.si`. A row matches an instruction when the bits of its mask have its values. The encodings come from the RISC-V specification, and no two rows match one instruction. The field `mem` of the Chisel bundle is `mem_val`, the name of the column of the table, because `mem` is a keyword of Silicon.

The Chisel table marks some columns as free (`X`), for example `rxs1` of ECALL. Each signal of an encoding that no row names is free too, except `legal`, which is 0. The minimizer of the Chisel source chooses each free value. The port has no free value. A free column is 0, and each signal of an illegal encoding is 0.

A check in scratch compares the decode with the decode logic of the reference `Rocket`. Yosys proves with `sat` that the two are equal on each encoding for `legal`, and on each legal encoding for each signal. This includes the free columns of the legal rows. On illegal encodings, the reference gives other values for `rxs1`, `rxs2`, `wxd`, `sel_alu1`, `mem_cmd`, `csr`, and `amo`. The core reads some of these signals also for an illegal instruction, for example for the stalls of a hazard and for `io_dmem_req_bits_cmd`.

`decode_completed(inst)` adds these values. It is the don't-care completion that the Chisel minimizer chose for `TinyRocketConfig`. The completion is a fact about the reference function, read from the reference netlist. It changes no signal of a legal instruction. Another configuration or another version of the generator has another completion. `decode` stays the specified function, and the core uses `decode_completed`.

The completion is a table of 17 cubes: a mask, a value, and the signals that the cube sets. The first three cubes are LR.W with a `funct3` other than 2, which the minimizer decodes as LR.W. The other cubes are ECALL, EBREAK, MRET, DRET, WFI, and CEASE with other values in the low four bits of the opcode. The minimizer gives them the CSR command of a system instruction. A tool in scratch made the cubes from the reference function, not from its text. It removed the legal encodings from each term of each signal, and it merged the cubes that remained.

### The pipeline of `Rocket`

`Rocket` is a pipeline of five stages: fetch in the front end, decode, execute, memory, and write-back. The port follows the Chisel class line by line for this configuration. The children have the instance names of the reference:

| Instance | Module | Note |
| -- | -- | -- |
| `ibuf` | `IBuf` | The instruction buffer. The reference has the child `exp` in it, and the port calls the function `expand` |
| `csr` | `CSRFile` | Its one clock is the clock of the core. The reference drives both of its clocks with that clock |
| `bpu` | `BreakpointUnit` |  |
| `alu` | `RocketALU` |  |
| `div` | `MulDiv` | It computes each multiply and each divide |
| `ll_arb` | `LLWBArbiter` | The arbiter of the late writes, with `priority_arbiter` of the package `util`. Its inputs are `requests`, `in` upstream. The inputs 1 and 2 (RoCC and the vector unit) are off |
| `PlusArgTimeout` | None | The reference has this instance. With `SYNTHESIS`, it has only a reader of a plus argument, and nothing reads its output. The port does not have it |

The register file is a register array `rf` of 31 words, because a Silicon memory has no read in the same cycle ([issue #698](https://github.com/zarubaf/silicon/issues/698)). The register `xN` is the word `rf[~N]`, as the Chisel `RegFile` indexes its memory. Thus the word `i` pairs with the word `i` of the reference memory `rf_ext`. Nothing writes `x0`, and a read of `x0` takes the bypass source 0.

The registers have the upstream names. The state of each of the execute, memory, and write-back stages is two record registers. `ex_ctrl`, `mem_ctrl`, and `wb_ctrl` are each one `decode::IntCtrlSigs`, as the Chisel bundle registers are. `ex_reg`, `mem_reg`, and `wb_reg` hold the registers with the prefixes `ex_reg_`, `mem_reg_`, and `wb_reg_`. Thus the reference register `ex_reg_pc` is the leaf `ex_reg.pc` of the port. `mem_reg.br_taken` is `mem_br_taken` upstream. These Chisel registers are not in the port:

- A register with a prefix `ex_reg_`, `mem_reg_`, or `wb_reg_` that nothing reads in this configuration, for example `wb_reg_rs2` and `ex_reg_btb_resp`. The reference does not have them either.
- The four registers of the trace, `coreMonitorBundle_rd0val_REG` and the three others. The reference declares and updates them, but it reads them only outside `SYNTHESIS`. Thus a proof map has them as bits of the reference with no line.
- A register with such a prefix and no reset that only takes a constant, for example `ex_reg_hls` and `mem_reg_sfence`. `firtool` gives such a register its constant.

The fields of `IntCtrlSigs` that nothing reads, for example `mem_ctrl.sel_alu1`, are in the port, and the reference does not have them. The field `vec` of `mem_ctrl` takes the constant 0 at the copy from `ex_ctrl`, because the execute stage has no vector instruction. `firtool` removes such fields, so the reference does not have them. Each such field holds its own value when its stage takes nothing, so its only reader is itself. The Silicon backend removes such a register too ([issue #977](https://github.com/zarubaf/silicon/issues/977)). They are 34 fields with 60 bits. The backend also removes 14 fields that the reference keeps: `rxs1`, `rxs2`, `rfs1`, `rfs2`, and `wfd` of the three stages, without `ex_ctrl.rxs2`. In the reference, only the trace `$fwrite` inside `ifndef SYNTHESIS` reads them, and this port has no trace. Thus the module `Rocket` emits 119 registers outside its children. The reference has 133 registers, not counting its four trace registers: 102 in the module, and the 31 words of `rf` in a child. The backend removes the 14 fields from the frozen form in `tests/sec/designs/rocket_flat.si` too, so it also emits 119.

Three registers have names that `firtool` made in the reference. The port gives each a name of its role: `sboard` is `_r`, the register of the upstream class `Scoreboard`. `div_req_fired` is `div_io_kill_REG`, a `RegNext` with no upstream name. `dcache_blocked_reg` is `dcache_blocked_blocked`, the local `blocked` of the upstream block `dcache_blocked`. `mem_reg.slow_bypass` is `mem_mem_cmd_bh` in the reference, because `firtool` names it after the value that reads it.

The ports are records. Each bundle of the Chisel class is a port with the name of the bundle. A bundle can have fields in both directions. Then the port with the name of the bundle and `_back` holds the fields that the core reads:

| Port | Direction | Type | Chisel |
| -- | -- | -- | -- |
| `hartid` | In | `UInt[config::HART_ID_BITS]` | `io.hartid` |
| `interrupts` | In | `csr::CoreInterrupts` | `io.interrupts` |
| `imem` | Out | `ToFrontend` | `io.imem`: the redirect `req`, `might_request`, the ready of the response, the flags of the two predictor updates, and `flush_icache` |
| `imem_back` | In | `FromFrontend` | `io.imem.resp`, the fetch response |
| `dmem`, `dmem_back` | Out, in | `hellacache::ToHellaCache`, `hellacache::FromHellaCache` | `io.dmem` |
| `ptw` | Out | `ptw::DatapathPTW` | `io.ptw`: the status, the PMP entries, and the custom CSRs |
| `wfi` | Out | `Bool` | `io.wfi` |

`dmem` and `dmem_back` have the full records of `hellacache.si`. `imem`, `imem_back`, and `ptw` hold the groups of their bundles that the reference has. The Chisel class has more ports: the other fields of `io_imem` and `io_ptw`, and the groups `io_fpu`, `io_rocc`, `io_trace`, `io_bpwatch`, `io_cease`, `io_traceStall`, and `io_reset_vector`. In `TinyRocketConfig`, no module reads them, or a parent drives them with a constant. Thus the port does not have them (see [Rules of a port](#rules-of-a-port)). The core reads some inputs of these groups. The port gives them the value that the tile gives them in this configuration:

| Chisel input | Value |
| -- | -- |
| `io_rocc_cmd_ready` | 0: no RoCC |
| `io_fpu_toint_data` | 0: no FPU |
| `io_traceStall` | 0 |

The pair `rocket_records` binds each input of `dmem_back` that the flat form does not have. It ties four of them to the value that the flat form gives them: `s2_xcpt.gf_ld` and `s2_xcpt.gf_st` are 0, `clock_enabled` is 1, and `perf.release` is 0. The core reads none of the other 23 such inputs. A `free` line gives each of them a free value in each cycle, so the proof holds for each value. A later read of one of them makes the pair fail. The flat form does not have 61 outputs of the package. `core.si` drives 7 of them with a literal: `phys`, `no_alloc`, `no_xcpt`, `data`, and `mask` of `dmem.req`, `dmem.s1_data.mask`, and `dmem.s2_kill`. A `constant` line claims the value 0 of each, and the pair checks it in each step. The pair leaves out the other 54 outputs. The vectors of [`core_ports.si`](../../tests/source/lib/rocket/core_ports.si) check such outputs that have logic.

The core uses `decode_completed`. It ties the inputs of `csr` that the reference ties. The custom CSRs get no stall and no write from outside. The inputs of the hypervisor, the FPU, and RoCC are 0.

### The logic of `Rocket`

Each rule of priority is one list, in the order of the Chisel source. The first entry with its flag set wins:

| List | Entries in the order of their priority |
| -- | -- |
| `bypass_sources` | x0, the execute stage, the memory stage without a memory access, and the load data of the memory stage. The decode stage finds the first source that writes the register, and the execute stage reads its data one cycle later |
| `hazard_targets` | `rs1`, `rs2`, and `rd` of the instruction in the decode stage. Each target that the instruction uses and that is not x0 counts |
| The exceptions of the decode stage | The interrupt, a trigger that enters debug mode (the cause 14), and a breakpoint. Then the page fault, the guest page fault, and the access fault of each half of the fetch. Then a virtual instruction and an illegal instruction |
| The exceptions of the memory stage | The exception of an earlier stage, a misaligned target of a branch or a jump, and a breakpoint of a load or a store. A trigger comes before a breakpoint exception |
| The exceptions of the write-back stage | The exception of an earlier stage, then the exceptions of the data cache. These are the page fault, the guest page fault, the access fault, and the misaligned address. Each comes first for a store, then for a load |

With no flag set, an exception list gives the cause of its last entry, as the Chisel `PriorityMux` does. A stage register takes that cause. The cause codes are the variants of `isa::Exception`.

The decode stage stalls on a hazard with a later stage that cannot bypass:

| Stage | Instructions that it cannot bypass |
| -- | -- |
| Execute | A CSR instruction, JALR, a memory access, an instruction of `MulDiv`, an FPU instruction, and a RoCC instruction |
| Memory | A CSR instruction, an SC, and a memory access smaller than a word. An instruction of `MulDiv`, an FPU instruction, a RoCC instruction, and a vector instruction |
| Write-back | An instruction that sets the scoreboard: an instruction of `MulDiv`, a missed load, a RoCC instruction, and a vector instruction |

The scoreboard `sboard` holds the registers of the late writes. The decode stage also stalls for a single step, a blocked data cache, a busy divider, and a fence. A CSR stall and the pause of a FENCE stall it too.

## `AMOALU`

`AMOALU(OPERAND_BITS)` is the ALU of the atomic memory operations (AMOs) of the data cache, as the Chisel class with its parameter `operandBits`. It gives the value that the cache stores for a command. The data cache of `TinyRocketConfig` has one, `AMOALU(32)`. The module has no register.

| Port | Direction | Type | Meaning |
| -- | -- | -- | -- |
| `cmd` | In | `MemoryCommand` | The memory command |
| `lhs` | In | `UInt[OPERAND_BITS]` | The old value in memory |
| `rhs` | In | `UInt[OPERAND_BITS]` | The operand of the request |
| `out_unmasked` | Out | `UInt[OPERAND_BITS]` | The value to store |

| `cmd` | `out_unmasked` |
| -- | -- |
| `XaAdd` | `lhs + rhs` |
| `XaXor`, `XaOr`, `XaAnd` | The XOR, the OR, and the AND of the operands |
| `XaMin`, `XaMax` | The smaller and the larger operand, as signed values |
| `XaMinu`, `XaMaxu` | The smaller and the larger operand, as unsigned values |
| `XaSwap`, and each code that is no AMO, also a code with no variant | `rhs` |

The Chisel class also has the input `mask` and the output `out`. With a mask, an operand wider than 32 bits holds an AMO on a narrower part, and `out` merges the bytes of the mask. The data cache reads only `out_unmasked`, and at 32 bits the ALU reads no mask. Thus the port has neither, and each AMO takes the whole operand. The reference has neither too. Upstream, the logic AMOs share one XOR and one AND. The port writes each AMO as one arm of a `match` on the command.

## `PMAChecker`

`PMAChecker(PADDR_BITS, R)` gives the physical memory attributes (PMAs) of a physical address of `PADDR_BITS` bits. These are the properties of the manager whose region holds the address. An address that no manager holds gets no property. The TLBs of the tile use it. The module has no register.

| Port | Direction | Type | Meaning |
| -- | -- | -- | -- |
| `paddr` | In | `UInt[PADDR_BITS]` | The physical address |
| `resp` | Out | `PMAProperties` | The properties of the address |

`PMAProperties` has the fields of the Chisel bundle `resp`. `cacheable` tells that the manager can cache the address. `r`, `w`, and `pp` allow a read, a full write, and a partial write. `al` and `aa` allow a logical and an arithmetic AMO. `x` allows a fetch, and `eff` tells that an access has side effects.

`R` is the list of the managers, the parameter `manager` of the Chisel class. A manager is a `PMARegion`: a `tl::Range` and its `PMAProperties`. The range helpers of the package `tilelink` check that the size of each region divides its base and that no two regions overlap. A `static_assert` rejects another list. Thus the properties of an address are the OR of the properties of each region that holds it.

The parent passes `config::ADDRESS_MAP`, the address map of `TinyRocketConfig` ([issue #678](https://github.com/zarubaf/silicon/issues/678), decision D4). The memory map that Chipyard writes for the configuration gives each region and its permissions. A device has registers, and an access to it has side effects. No manager caches:

| Region | Base | Size | Class |
| -- | -- | -- | -- |
| The debug module | `0x0` | 4 KiB | A device, and a fetch is legal |
| The register of the boot address | `0x1000` | 4 KiB | A device |
| The error device | `0x3000` | 4 KiB | A memory |
| The boot ROM | `0x1_0000` | 64 KiB | A ROM: a read and a fetch only |
| The clock gater and the reset setter of the tile | `0x10_0000`, `0x11_0000` | 4 KiB each | A device |
| The CLINT | `0x200_0000` | 64 KiB | A device |
| The PLIC | `0xC00_0000` | 64 MiB | A device |
| The UART | `0x1002_0000` | 4 KiB | A device |
| The scratchpad of the tile | `0x8000_0000` | 16 KiB | A memory |

No manager of the configuration caches, so `cacheable` is always false. Thus `firtool` removed the output `io_resp_cacheable` of the reference.

## `IntXbar`

`IntXbar(NUMS)` joins the interrupt lines of its sources into one vector, as the Chisel `IntXbar` does. The source `i` has `NUMS[i]` lines, the number that diplomacy gives upstream. The lines of the source 0 are first, at the low indices. The module has no logic.

| Port | Direction | Type | Meaning |
| -- | -- | -- | -- |
| `sources[i]` | In | `[Bool; NUMS[i]]` | The lines of the source `i`, `in` upstream. `in` is a keyword |
| `out` | Out | `[Bool; N]` | The vector of the lines, `out` upstream. `N` is the sum of `NUMS` |

The tile passes `config::TILE_INTERRUPTS`. The debug module has 1 line, the CLINT has 2 (the software and the timer interrupt), and the PLIC has 1.

A top selection takes only literal arguments, and a list is no literal. Thus the pairs `pma` and `intxbar` have a wrapper of their own in [`tests/sec/designs/tile_leaves/`](../../tests/sec/designs/tile_leaves), which passes the list of the configuration. An edit of a pair changes only its root directory, so the mutant pairs `pma_mutant` and `intxbar_mutant` change the wrapper, not the package. Thus these two mutants show that the pair can fail, not that it guards the package. No committed mutant of `pma.si`, `interrupts.si`, or `config.si` exists until an edit can reach a package of the deps map ([issue #1048](https://github.com/zarubaf/silicon/issues/1048)).

## `ScratchpadSlavePort`

`ScratchpadSlavePort(P)` is the TileLink port of the scratchpad of the tile. The data cache of `TinyRocketConfig` is a scratchpad, and the other clients of the system reach it through this port. The port is a manager of TileLink with the link parameters `P`, and it is a requestor of the data cache, the requestor 1 of `HellaCacheArbiter`. It serves one request at a time.

| Port | Direction | Type | Meaning |
| -- | -- | -- | -- |
| `in_a` | In | `b::Valid[tl::A[P]]` | The requests, the node `in` upstream. `in` is a keyword |
| `in_a_ready` | Out | `Bool` | The port takes a request |
| `in_d` | Out | `b::Valid[tl::D[P]]` | The responses |
| `in_d_ready` | In | `Bool` | The client takes a response |
| `dmem` | Out | `ToHellaCache` | The requests to the data cache |
| `dmem_back` | In | `FromHellaCache` | The answers of the data cache |

Upstream, diplomacy gives the link parameters. The tile passes `config::SCRATCHPAD_TL`, the link behind the fragmenter of the scratchpad. Its address and its data have 32 bits, its source has 13 bits, and its largest size is 4 bytes. A `static_assert` rejects a link with TL-C and a beat that is not a word of the data cache, as upstream. Another `static_assert` rejects an address or a size that does not fit a request of the cache.

The state is the enum `ScratchpadState`, with the codes of the Chisel source:

| State | Meaning |
| -- | -- |
| `Init` (4) | After the reset. Each request is a write here, so that the command has no `x`. The first request moves the port to `Ready` |
| `Ready` (0) | The port takes a request and sends it to the cache |
| `Wait1` (1) | The cache has the request in stage 1. The port does not kill it |
| `Wait2` (2) | The response of the cache comes. It goes out on D in the same cycle, and the port can take the next request |
| `Grant` (5) | D was not ready. The port keeps the response until D takes it |
| `Replay` (3) | The cache gave a nack. The port sends the kept request again |

The port requests in `Ready` and in `Wait2` before it knows that it can take the request. When the cache gives no response in `Wait2`, the kill of stage 1 ends that request. The register `acq` keeps the request with no reset value. The register `resp_data` keeps the data of the response after `Wait2`, as `holdUnless` of the Chisel source.

A request becomes a command of the data cache: `PutFullData` a write, `PutPartialData` a partial write, `Get` a read, and `ArithmeticData` and `LogicalData` the AMO of their `param`. A `param` with no AMO, and an opcode of TL-C, give a read. A `PutPartialData` whose mask has each byte of its size is a full write, so that the cache does no read. A response is an `AccessAck` for a put, and an `AccessAckData` for each other request.

`store_mask(size, addr)` of the member `amoalu` gives the bytes of an access, as `StoreGen(size, addr, _, 4).mask` upstream. The data cache will use it too.

The reference has no output for the constant fields of a request to the cache and of a response on D. It also has no input for the fields of the cache that the port does not read. A top selection takes no record, so the pair `scratchpad` has the wrapper `TileScratchpadSlavePort` in [`tests/sec/designs/tile_leaves/`](../../tests/sec/designs/tile_leaves), which passes `config::SCRATCHPAD_TL`. An edit reaches only that root directory, so the mutant pair `scratchpad_mutant` changes the wrapper. It shows that the pair can fail, not that it guards the package ([issue #1048](https://github.com/zarubaf/silicon/issues/1048)).

## `TLB`

`TLB()` is the TLB of the Chisel class for a configuration without virtual memory. The front end has one for each fetch, `frontend.tlb` in the reference, and the data cache has one for each load and store. The reference puts the TLB of the data cache into `DCache`. The module has no register and no clock.

| Port | Direction | Type | Meaning |
| -- | -- | -- | -- |
| `req` | In | `TLBReq` | The request: `vaddr`, `size` (the base-2 logarithm of the bytes), `cmd` (a `MemoryCommand`), and `prv` |
| `ptw` | In | `ptw::DatapathPTW` | `io.ptw`: the status and the PMP entries of the core. The TLB reads `status.debug` and `pmp` |
| `resp` | Out | `TLBResp` | `paddr`, and the faults `ae` and `ma`, each a `TLBExceptions` with `ld`, `st`, and `inst` |

The parameters come from [`config.si`](config.si): `PMP_ENTRIES`, `PADDR_BITS`, `ADDRESS_MAP`, `DEBUG_MODULE`, and `USE_ATOMICS`. The children are `pmp`, a `PMPChecker(config::PMP_ENTRIES)`, and `pma`, a `PMAChecker` of `config::ADDRESS_MAP`, as in the reference.

The rules:

- The physical address is the virtual address.
- The TLB lets an access through when the PMP and the attributes of its region allow it. Outside debug mode, each access to the debug module fails.
- A fetch without the permission to execute is an access fault (`ae.inst`).
- A misaligned load or store in a region with side effects is an access fault. An LR and an SC are access faults too. An LR or an SC needs a cacheable region.
- A store, a flush, and `Wok` need the permission to write. A partial write, a logical AMO, and an arithmetic AMO also need the attributes `pp`, `al`, and `aa` of the region.
- A misaligned load or store sets `ma.ld` or `ma.st`. The pipeline finds a misaligned fetch, so `ma.inst` is 0, as upstream.

Two `static_assert` lines reject the configurations that the module cannot take. `config::USE_VM` must be false: the module has no page table and no TLB entry. No region of `config::ADDRESS_MAP` may be cacheable. Upstream, a cacheable region changes `cacheable`, the checks of an AMO and of a partial write, and the rule for an LR and an SC. These rules also depend on the kind of the data cache. Without a cacheable region, each data cache gets one result.

Without virtual memory, the TLB never misses and finds no page fault, so `miss`, `pf`, and `gf` are 0. No region is cacheable, so `cacheable` and `prefetchable` are 0. `must_alloc` is not 0: it is 1 for each LR and SC, and for a partial write or an AMO to a region without the attribute. But no parent of a supported configuration reads it, and the data cache of the reference has no logic for it. Thus `TLBResp` has none of these fields. The TLB asks for no walk, so it has no port `ptw.req`.

## `PTW`

`PTW(N)` is the page-table walker of `N` TLBs, as the Chisel class with its parameter `n`. The tile has two: the TLB of the data cache is the requestor 0, and that of the front end is the requestor 1. Without virtual memory, there is no page table, and no TLB asks for a walk. The module gives each requestor a copy of the state of the core that the TLB reads. It has no register and no clock.

| Port | Direction | Type | Meaning |
| -- | -- | -- | -- |
| `dpath` | In | `DatapathPTW` | The status, the PMP entries, and the custom CSRs of the core, `io.dpath` |
| `requestor` | Out | `[DatapathPTW; N]` | The same fields for each TLB, `io.requestor` |

`DatapathPTW` is the part of `DatapathPTWIO` that the core drives. Without virtual memory, the other fields of `TLBPTWIO` hold constants, so a requestor gets the same record. A `static_assert` rejects `config::USE_VM`. The reference has the child `arb`, an arbiter of the walk requests. Its inputs are the constant 0 of the two TLBs, and no cell reads its output. Thus the port has no arbiter.

## What is proven, and where

| Claim | Evidence | Where |
| -- | -- | -- |
| `MulDiv(8, 1)` is equal to the module `MulDiv` of the Chipyard reference of `TinyRocketConfig`, in each cycle from the reset on | `cargo xtask sec`: `PASS` by `smtbmc yices` in 1.9 s and by `abc pdr` in 1.7 s, with one step in each cycle. A `shared` line pairs each of the 8 registers (116 bits). The `port` lines of `muldiv_records` pair the 7 inputs and the 4 outputs of the reference with the record leaves. The flat wrapper `muldiv_mutant.si` against the reference fails. The pair `muldiv` of `tests/sec/chipyard/` passes on the text of today, and its mutant `muldiv_mutant` fails | First a run in scratch on #932. Now `just sec-chipyard`, with the reference only. CI does not run it (#673) |
| `MulDiv(8, 1)` is equal to the flat `MulDiv` of this package before the records, on the full interface, in each cycle | `muldiv_records` passes by `smtbmc yices`, and `muldiv_records_pdr` passes by `abc pdr`. A `port` line pairs each of the 11 flat ports with a leaf of a record port, and a `shared` line pairs each of the 8 registers. `muldiv_records_mutant` fails. [`muldiv_flat.si`](../../tests/sec/designs/muldiv_flat.si) holds the flat form | CI, `tests/sec/` |
| `MulDiv(16, 2)` and `MulDiv(4, 3)`, unrolls that the reference does not have: each operation, a divide by zero, an overflow, a wait for `resp_ready`, and a kill | The vectors of [`muldiv_unroll_16_2.si`](../../tests/source/lib/rocket/muldiv_unroll_16_2.si) and [`muldiv_unroll_4_3.si`](../../tests/source/lib/rocket/muldiv_unroll_4_3.si) in both front ends and in Verilator | CI |
| The results of each operation, a divide by zero, an overflow, a wait for `io_resp_ready`, and a kill | The vectors of [`muldiv.si`](../../tests/source/lib/rocket/muldiv.si) in both front ends and in Verilator | CI |
| The register map of the port finds a change of behavior | `muldiv_self` passes, and `muldiv_mutant` fails | CI, `tests/sec/` |
| `RocketALU` is equal to the module `RocketALU` of the Chipyard reference of `TinyRocketConfig`, in each cycle | `cargo xtask sec`: `PASS` by `smtbmc yices` in 0.7 s, with one step in each cycle and with steps. The module has no register. The tool needs a clock input, so each side is in a wrapper with a clock and a reset that the module does not read. 13 mutants of the port fail. The pair `alu` of `tests/sec/chipyard/` passes on the text of today with no clock, and its mutant `alu_mutant` fails | First a run in scratch, reported on [issue #678](https://github.com/zarubaf/silicon/issues/678). Now `just sec-chipyard`, with the reference only. CI does not run it (#673) |
| The results of the 32 function codes, the adder carry, the shifts, and the signed and unsigned compares | The vectors of [`alu.si`](../../tests/source/lib/rocket/alu.si) in both front ends and in Verilator | CI |
| The pair of the module finds a change of behavior | `alu_self` passes, and `alu_mutant` fails | CI, `tests/sec/` |
| `BreakpointUnit` is equal to the module `BreakpointUnit` of the Chipyard reference of `TinyRocketConfig`, in each cycle | `cargo xtask sec`: `PASS` by `smtbmc yices` in 0.7 s, with one step in each cycle and with steps. The module has no register. The tool needs a clock input, so each side is in a wrapper with a clock and a reset that the module does not read. 10 mutants of the port fail. The pair `breakpoint` of `tests/sec/chipyard/` passes on the text of today by `smtbmc yices`, and its mutant `breakpoint_mutant` fails. It has one `free` line for `dmode`, which the reference does not have. | First a run in scratch, reported on [issue #678](https://github.com/zarubaf/silicon/issues/678). Now `just sec-chipyard`, with the reference only. CI does not run it (#673) |
| The results of each match mode, each kind bit, each action, and debug mode | The vectors of [`breakpoint.si`](../../tests/source/lib/rocket/breakpoint.si) in both front ends and in Verilator | CI |
| The pair of the module finds a change of behavior | `breakpoint_self` passes, and `breakpoint_mutant` fails | CI, `tests/sec/` |
| `RVCExpander` is equal to the module `RVCExpander` of the Chipyard reference of `TinyRocketConfig`, in each cycle | `cargo xtask sec`: `PASS` by `smtbmc yices` in 1.2 s, with one step in each cycle and with steps. The module has no register. The tool needs a clock input, so each side is in a wrapper with a clock and a reset that the module does not read. 13 mutants of the port fail. The pair `rvc` of `tests/sec/chipyard/` passes on the text of today by `smtbmc yices`, and its mutant `rvc_mutant` fails. It has only `port` lines. | First a run in scratch, reported on [issue #678](https://github.com/zarubaf/silicon/issues/678). Now `just sec-chipyard`, with the reference only. CI does not run it (#673) |
| The results of each instruction of RV32C, each reserved code, and the 32-bit instructions | The vectors of [`rvc.si`](../../tests/source/lib/rocket/rvc.si) in both front ends and in Verilator | CI |
| The pair of the module finds a change of behavior | `rvc_self` passes, and `rvc_mutant` fails | CI, `tests/sec/` |
| `RVCExpander` is equal to the flat `RVCExpander` of this package before the records, on the full interface, for each input word | `rvc_records` passes by `smtbmc yices`, and `rvc_records_pdr` passes by `abc pdr`. Six `port` lines pair the flat ports with the leaves of the records. `rvc_records_mutant` and `rvc_records_mutant_pdr` fail, and `cosim` finds the mutant | CI, `tests/sec/` |
| `PMPChecker` is equal to the module `PMPChecker_s2` of the Chipyard reference of `TinyRocketConfig`, in each cycle | `cargo xtask sec`: `PASS` by `smtbmc yices` in 0.7 s, with one step in each cycle and with steps. The module has no register. The tool needs a clock input, so each side is in a wrapper with a clock and a reset that the module does not read. 12 mutants of the port fail. The pair `pmp` of `tests/sec/chipyard/` passes on the text of today by `smtbmc yices`, and its mutant `pmp_mutant` fails. It has only `port` lines. | First a run in scratch, reported on [issue #678](https://github.com/zarubaf/silicon/issues/678). Now `just sec-chipyard`, with the reference only. CI does not run it (#673) |
| The four modes, the borders of a region, the priority, the lock bit, the permissions, and the defaults | The vectors of [`pmp.si`](../../tests/source/lib/rocket/pmp.si) in both front ends and in Verilator | CI |
| The pair of the module finds a change of behavior | `pmp_self` passes, and `pmp_mutant` fails | CI, `tests/sec/` |
| `PMPChecker(8)` is equal to the flat `PMPChecker` of this package before the records, on the full interface | `pmp_records` passes by `smtbmc yices`. `abc pdr` gives no proof in its time limit of 300 s, so `pmp_records_pdr` is `UNKNOWN` ([issue #946](https://github.com/zarubaf/silicon/issues/946)). The same engine proves the flat form against itself, and the records against themselves, in 2 s. A `port` line pairs each of the 61 flat ports with a leaf of a record port. `pmp_records_mutant` fails. [`pmp_flat.si`](../../tests/sec/designs/pmp_flat.si) holds the flat form | CI, `tests/sec/` |
| `PMPChecker(3)`: the four modes on each entry, the TOR range of each entry, the priority of each pair of entries, the lock bit, and the defaults | The vectors of [`pmp_n3.si`](../../tests/source/lib/rocket/pmp_n3.si) in both front ends and in Verilator | CI |
| `IBuf` is equal to the module `IBuf` of the Chipyard reference of `TinyRocketConfig`, in each cycle from the reset on | `cargo xtask sec`: `PASS` by `smtbmc yices` in 2.3 s, with one step in each cycle. A `port` line pairs each flat port of the reference with a leaf of a record port. A `shared` line pairs each of the 7 registers, and `buf_data[15:0]` pairs with `buf.data`. The bits with no line are 16/0: the high half of `buf_data`, which no logic reads. `cargo xtask cosim` finds no mismatch in 12,000 cycles. The flat port before the records passed in 1.6 s, and 14 mutants of it fail. The run was before the Chisel names of the records and the registers. The names change no logic, and `ibuf_records` still passes. The pair `ibuf` of `tests/sec/chipyard/` passes on the text of today by `smtbmc yices`, and its mutant `ibuf_mutant` fails. It has `port` and `shared` lines, and the bits with no line are 16/0. | First a run in scratch, reported on [issue #678](https://github.com/zarubaf/silicon/issues/678). Now `just sec-chipyard`, with the reference only. CI does not run it (#673) |
| `IBuf` is equal to the flat `IBuf` of this package before the records, in each cycle from the reset on | `ibuf_records` passes with `port` and `shared` lines, and `ibuf_records_mutant` fails. [`ibuf_flat.si`](../../tests/sec/designs/ibuf_flat.si) holds the flat form | CI, `tests/sec/` |
| Each kind of instruction, back-pressure, a kill, the exceptions, and the replays | The vectors of [`ibuf.si`](../../tests/source/lib/rocket/ibuf.si) in both front ends and in Verilator | CI |
| The register map of the port finds a change of behavior | `ibuf_self` passes, and `ibuf_mutant` fails | CI, `tests/sec/` |
| `HellaCacheArbiter(2)` is equal to the module `HellaCacheArbiter` of the Chipyard reference of `TinyRocketConfig`, in each cycle | `cargo xtask sec`: `PASS` by `smtbmc yices` and by `abc pdr`, each in 1.1 s, with one step in each cycle. A `shared` line pairs each of the 2 registers (2 bits). The Silicon side is the wrapper with the ties above. The tool needs a reset input on both sides, so the reference is in a wrapper with a reset that it does not read. The miter pairs the 34 inputs and the 33 outputs of the reference by name. `arbiter_mutant.si` against the reference fails with each engine. The flat port before the records passed in 0.9 s, and 12 mutants of it fail. The pair `arbiter` of `tests/sec/chipyard/` passes on the text of today by `smtbmc yices`, and its mutant `arbiter_mutant` fails. Its map has 67 `port`, 2 `shared`, 8 `tie`, 41 `free`, and 74 `drop` lines. The `tie` lines give the values of the table above. The tie `dprv` = 3 of the requestor 0 holds, because the pair `csr` claims the constant 3 for `status.dprv`. Each of the 74 `drop` lines names an output of the package that the reference does not have. No pair compares these outputs until a pair of the tile exists ([issue #1019](https://github.com/zarubaf/silicon/issues/1019)). The pairs of `Rocket` claim `no_xcpt` 0 and `s1_data.mask` 0 of `dmem`, and the pair `csr` claims `status.dprv` 3, which `core.si` connects to `dmem.req.dprv`. Thus the ties of the requestor 0 agree with the claims of the core. This link is an argument on paper: no pair connects the core to the arbiter until the pair of the tile exists. | First a run in scratch on #922. Now `just sec-chipyard`, with the reference only. CI does not run it (#673) |
| `HellaCacheArbiter(2)` is equal to the flat `HellaCacheArbiter` of this package before the records, on the full interface, in each cycle | `arbiter_records` passes by `smtbmc yices`, and `arbiter_records_pdr` passes by `abc pdr`. A `port` line pairs each of the 189 flat ports with a leaf of a record port, and a `shared` line pairs each of the 2 registers. `arbiter_records_mutant` fails. [`arbiter_flat.si`](../../tests/sec/designs/arbiter_flat.si) holds the flat form | CI, `tests/sec/` |
| `HellaCacheArbiter(3)`: the priority of three requestors, the index of two bits in the tag, the signals of stages 1 and 2, and the responses | The vectors of [`arbiter_n3.si`](../../tests/source/lib/rocket/arbiter_n3.si) in both front ends and in Verilator. From the zero start, no vector reaches the default of `select_or` | CI |
| The priority, the tags, the signals of stages 1 and 2, and the responses | The vectors of [`arbiter.si`](../../tests/source/lib/rocket/arbiter.si) in both front ends and in Verilator | CI |
| The register map of the port finds a change of behavior | `arbiter_self` passes, and `arbiter_mutant` fails | CI, `tests/sec/` |
| `CSRFile` is equal to the module `CSRFile` of the Chipyard reference of `TinyRocketConfig` with its two clocks tied, in each cycle from the reset on | `cargo xtask sec`: `PASS` by `smtbmc yices` in 9.9 s with one step in each cycle. It also passes in 10.8 s in steps, with the reset clock `clock`. For the steps, each side has a second clock that no register uses. A `shared` line pairs each of the 84 registers (795 bits on each side), and no bit has no line. 38 mutants of the port fail. The pair `csr` of `tests/sec/chipyard/` passes on the text of today by `smtbmc yices`, and its mutant `csr_mutant` fails. In the runs of 2027-01-01, the pair took 47 to 50 s. The time depends on the host. Its map has 103 `port`, 84 `shared`, 2 `tie`, 15 `free`, 97 `constant`, 26 `drop`, and 1 `same-clock` line. The `same-clock` line ties the two clocks, and the `tie` lines give 0 to `stall` and `set` of the custom CSR 0. The `constant` lines claim 3 for `status.prv` and `status.dprv`. They also claim the value of 95 outputs of the package that the reference does not have and that hold one value in this configuration. These are each field of `gstatus`, `hstatus`, `ptbr`, `hgatp`, and `vsatp`, and the fields of `status` of the modes that the hart does not have. The others are `fcsr_rm`, `fiom`, the 5 fields of `decode` for F, V, and RoCC, and the values of the custom CSRs 1 to 3. The pair `csr_core` has the same `constant` lines and `rw_stall` 0. Each `drop` line names an output of the package with logic that the reference does not have. The core reads two such outputs. The pair `breakpoint` proves its outputs for each value of `bp.dmode`. `rw_stall` is 0 under the ties, which `core.si` drives too. | First a run in scratch, reported on [issue #678](https://github.com/zarubaf/silicon/issues/678). Now `just sec-chipyard`, with the reference only. CI does not run it (#673) |
| Each CSR with its legal bits, the PMP locks, the counters, traps, interrupts, WFI, debug mode, the breakpoint, the decode checks, and CEASE | The vectors of [`csr.si`](../../tests/source/lib/rocket/csr.si) and [`csr_trap.si`](../../tests/source/lib/rocket/csr_trap.si), in both front ends and Verilator | CI |
| The outputs that the reference does not have: the fields with logic, the trace, the custom CSRs, and the constants | The vectors of [`csr_ports.si`](../../tests/source/lib/rocket/csr_ports.si) and [`csr_constants.si`](../../tests/source/lib/rocket/csr_constants.si), in both front ends and Verilator | CI |
| The pair of the module finds a change of behavior | `csr_self` passes, and `csr_mutant` fails | CI, `tests/sec/` |
| `CSRFile` with its records is equal to the flat `CSRFile` before the rewrite, on each flat port that it has, in each cycle from the reset on | `csr_records` passes by `smtbmc yices`, and `csr_records_pdr` passes by `abc pdr`. A `port` line pairs each of 243 flat ports with a record leaf, and a `shared` line pairs each of the 84 register leaves. The other 21 flat ports are the outputs with one fixed value that the port does not have. A `constant` line claims the value of each, and the miter asserts it in each step. [`csr_flat.si`](../../tests/sec/designs/csr_flat.si) holds the flat form. `csr_records_mutant` fails | CI, `tests/sec/` |
| The decode of `Rocket` is equal to the decode logic of the reference `Rocket` of `TinyRocketConfig` on each legal encoding, and its `legal` is equal on each encoding | Yosys `sat` on a miter of the two in scratch. The decode logic of the reference is inside the module `Rocket`, so the check reads it out of that text into a module of its own | A run in scratch, reported on [issue #678](https://github.com/zarubaf/silicon/issues/678). The reference text is not in the repository (#673), so CI does not repeat it |
| The signals of each row of the decode table, and 0 for illegal encodings | The vectors of [`decode.si`](../../tests/source/lib/rocket/decode.si) in both front ends and in Verilator | CI |
| `decode_completed` is equal to the decode logic of the reference on each encoding, for `legal` and each of the 18 signals of the reference. It is equal to `decode` on each legal encoding | Yosys `sat -prove` on two miters in scratch | A run in scratch, reported on [issue #678](https://github.com/zarubaf/silicon/issues/678) |
| `Rocket` with each child flat equals the reference `Rocket` of `TinyRocketConfig` in each cycle from the reset on | `cargo xtask sec`: `PASS` by `smtbmc yices` in 268 s, with one step in each cycle. A `shared` line pairs each of the 232 registers, the 31 words of the register file included. The bits with no line are 128/0. The reference has 236 registers with 2,778 bits, and the port has 232 with 2,650 bits. The 128 bits with no line are the four trace registers of the reference. They stay in the netlist with free power-on values. Nothing reads them under `SYNTHESIS`, and the `PASS` shows that no output depends on them. A reference mutant that routes one such bit to an output fails in cycle 0. The six inputs that the port gives a constant are ports that the reference does not have, so they weaken nothing. In steps, the flat pair gives `UNKNOWN` at the engine limit, with no counterexample. The flat proof takes about 270 s, and the engine limit is 300 s, so a slower host can give `UNKNOWN`. 33 of 35 mutants of the port fail. The other 2 are equal to the port. A write of `x0` hits no word. Without a hypervisor, the CSR file gives no virtual instruction. `cargo xtask cosim` finds no mismatch in 12,000 cycles over 8 seeds | A run in scratch, reported on [issue #678](https://github.com/zarubaf/silicon/issues/678). The reference text is not in the repository (#673), so CI does not repeat it |
| The same, with `alu`, `bpu`, `div`, `ibuf`, and `ll_arb` as stand-ins by their own proofs | `PASS` by `abc pdr` in 352 s. Each child proof passes in 2 s or less, and `csr` is flat. The subject of each child proof is the emitted SystemVerilog of the library module. A Silicon top cannot be a module of a package ([issue #801](https://github.com/zarubaf/silicon/issues/801)) | The same |
| The two rows above ran on the flat `IBuf`. `Rocket` with the `IBuf` of records is equal to `Rocket` with the flat `IBuf`, in each cycle from the reset on | `cargo xtask sec`: `PASS` by `smtbmc yices` in 8.7 s. The register map comes from the names, with 7 lines for the registers of `ibuf`. The bits with no line are 16/0, the high half of `buf_data`. The run was before the Chisel names of the records and the registers | A run in scratch on this change |
| The register map of `Rocket` finds a change of behavior | `rocket_self` passes, and `rocket_mutant` fails | CI, `tests/sec/` |
| `Rocket` of the package is equal to the flat `Rocket` of commit `971f0e7f`, in each cycle from the reset on | `rocket_records` passes by `smtbmc yices`, and `rocket_records_pdr` passes by `abc pdr`. [`rocket_flat.si`](../../tests/sec/designs/rocket_flat.si) holds the flat form. The map has 105 `port` lines, 4 `tie` lines, 23 `free` lines, 7 `constant` lines, and 54 `drop` lines. It has 119 `shared` lines, one for each register leaf of the core, with the 31 words of `rf`. Five `child` lines make `ibuf`, `csr`, `bpu`, `alu`, and `div` stand-ins: both sides make them from the text of the package, and their own pairs prove them. The bits with no line are 0/0. `rocket_records_mutant` fails. Each of `rocket_records_mutant_no_xcpt`, `rocket_records_mutant_s2_kill`, and `rocket_records_mutant_store_mask` drives one output of a `constant` line with logic, and each fails | CI, `tests/sec/` |
| `decode_completed` is equal to the decode of commit `971f0e7f` on each encoding | `decode_records` passes by `smtbmc yices`, with 29 `port` lines: the input word and each leaf of the control signals. [`decode_flat.si`](../../tests/sec/designs/decode_flat.si) holds the flat form. `decode_records_mutant` fails | CI, `tests/sec/` |
| `Rocket` as the top of the package is equal to its instance in the proof wrapper | `proven_pkg_rocket` and `proof_pkg_rocket` pass, and `proof_pkg_rocket_mutant` fails | CI, `tests/sec/` |
| `Rocket` runs a program to the end stores of an ISA model. The program has each class of instruction of RV32IMC, the bypasses, and a use after a load. It also has the multiplies and divides, the branches, the CSR instructions, and three traps | The vectors of [`core.si`](../../tests/source/lib/rocket/core.si) in both front ends and in Verilator. They do not check the cycle of an instruction | CI |
| `Rocket` takes an external interrupt in WFI and returns with MRET. It replays a load and a store after a nack. It enters and leaves debug mode on a halt request | The vectors of [`core_trap.si`](../../tests/source/lib/rocket/core_trap.si), as above | CI |
| The outputs of `Rocket` that the reference does not have. `no_resp` is correct for a load into x6 and into x0, a store with an offset, and an AMO. `keep_clock_enabled` is false while the front end holds a load invalid and while WFI stalls it. It comes from the decode stage. `dprv` is machine mode. This CSR file has no MPRV, so no vector separates `dprv` from `prv`. The status of `ptw` separates MIE from SIE, and the four custom CSRs have their values. The other new outputs of the data cache port are 0 | The vectors of [`core_ports.si`](../../tests/source/lib/rocket/core_ports.si), as above | CI |
| `Rocket` with a guest page fault of the data cache, a release of the data cache, or a data cache with its clock off | Nothing. The pairs tie `dmem_back.s2_xcpt.gf_ld`, `gf_st`, `perf.release`, and `clock_enabled` to the values of the flat form, and the vectors give the same values | None |
| The frozen form of `rocket_flat.si`, with the children of the package, is equal to the reference `Rocket` of `TinyRocketConfig`. So is the package `Rocket` | `just sec-chipyard`: the pairs `frozen` and `library` of `tests/sec/chipyard/` pass by `abc pdr` only. The children `ibuf`, `csr`, `bpu`, `alu`, and `div` are stand-ins by their own proofs: the pairs `ibuf`, `csr_core`, `breakpoint`, `alu`, and `muldiv` of the set. In the runs of 2027-01-01, on two host types, `frozen` took 22 to 42 s, and `library` took 20 to 38 s. With each child flat, they took up to 345 s, and `library` gave `UNKNOWN` on the slowest host type. `smtbmc yices` also proves both pairs with the stand-ins ([issue #978](https://github.com/zarubaf/silicon/issues/978)). The bits with no line are 142/0. The 10 mutant pairs of the core fail. Three of them drive an output of a `constant` line of `library` with logic | With the reference only. The manifest `tests/sec/chipyard/reference.toml` holds the record of the last run. In CI, the guard fails when a subject, a map, or a pair file differs from that run ([issue #984](https://github.com/zarubaf/silicon/issues/984), [issue #1019](https://github.com/zarubaf/silicon/issues/1019)) |
| The completion on its cubes, and `decode` elsewhere | The vectors of [`decode_completed.si`](../../tests/source/lib/rocket/decode_completed.si) in both front ends and in Verilator | CI |
| `AMOALU(32)` is equal to the module `AMOALU` of the Chipyard reference of `TinyRocketConfig`, for each input | `just sec-chipyard`: the pair `amoalu` passes by `smtbmc yices`, and its mutant `amoalu_mutant` fails. Its map has 4 `port` lines. 4 mutants of the port fail the pair and the vectors | With the reference only. CI does not run it (#673) |
| Each AMO on pairs of corner values, and each code that is no AMO, at 32 bits | The vectors of [`amoalu.si`](../../tests/source/lib/rocket/amoalu.si) in both front ends and in Verilator | CI |
| `AMOALU(64)`: the reference has no ALU of this width, so only the vectors test it | The vectors of [`amoalu_64.si`](../../tests/source/lib/rocket/amoalu_64.si) in both front ends and in Verilator | CI |
| `PMAChecker(32, config::ADDRESS_MAP)` is equal to the module `PMAChecker` of the Chipyard reference of `TinyRocketConfig`, for each address | `just sec-chipyard`: the pair `pma` passes by `smtbmc yices`, and its mutant `pma_mutant` fails. Its map has 8 `port` lines and 1 `constant` line, which claims the constant 0 of `cacheable`. 3 mutants of the library files, run by hand in scratch, fail the pair and the vectors | With the reference only. CI does not run it (#673) |
| The properties of each region of the map of the configuration, at its borders, and no property in the gaps | The vectors of [`pma.si`](../../tests/source/lib/rocket/pma.si) in both front ends and in Verilator | CI |
| `PMAChecker` with another map and an address of 16 bits: the reference has no such checker, so only the vectors test it | The vectors of [`pma_16.si`](../../tests/source/lib/rocket/pma_16.si) in both front ends and in Verilator | CI |
| `IntXbar(config::TILE_INTERRUPTS)` is equal to the module `IntXbar_i3_o1` of the Chipyard reference of `TinyRocketConfig`, for each input | `just sec-chipyard`: the pair `intxbar` passes by `smtbmc yices`, and its mutant `intxbar_mutant` fails. Its map has 8 `port` lines. 3 mutants of the library files, run by hand in scratch, fail the pair and the vectors | With the reference only. CI does not run it (#673) |
| Each value of the four interrupt lines of the tile | The vectors of [`interrupts.si`](../../tests/source/lib/rocket/interrupts.si) in both front ends and in Verilator | CI |
| `ScratchpadSlavePort(config::SCRATCHPAD_TL)` is equal to the module `ScratchpadSlavePort` of the Chipyard reference of `TinyRocketConfig`, in each cycle from the reset on | `just sec-chipyard`: the pair `scratchpad` passes by `smtbmc yices`, and its mutant `scratchpad_mutant` fails. A `shared` line pairs each of the 9 registers. Its map has 26 `port` lines, 41 `free` lines, and 16 `constant` lines. The bits with no line are 0/0. 6 mutants of the library files, run by hand in scratch, fail the pair and the vectors | With the reference only. CI does not run it (#673) |
| Each kind of TileLink request and each `param` of an AMO. A nack and its replay, and a D channel and a cache that are not ready. Requests back to back: a request waits in each state, and the next one comes in the cycle of the response. The sources 0 and 8191 | The vectors of [`scratchpad.si`](../../tests/source/lib/rocket/scratchpad.si) in both front ends and in Verilator | CI |
| `ScratchpadSlavePort` with a source of 4 bits: the reference has no such port, so only the vectors test it. They run the streams of requests with the sources 0 and 15. The source is the only field whose width follows from the parameter | The vectors of [`scratchpad_source4.si`](../../tests/source/lib/rocket/scratchpad_source4.si) in both front ends and in Verilator | CI |
| The bytes of `store_mask` for each size at each offset | The vectors of [`store_mask.si`](../../tests/source/lib/rocket/store_mask.si) in both front ends and in Verilator. The pair `scratchpad` reads only the full and partial masks of a put | CI |
| `IntXbar` with two sources of 2 and 3 lines: the reference has no such crossbar, so only the vectors test it | The vectors of [`interrupts_23.si`](../../tests/source/lib/rocket/interrupts_23.si) in both front ends and in Verilator | CI |
| `TLB()` is equal to the module `ITLB` of the Chipyard reference of `TinyRocketConfig`, for each input, with the children `pmp` and `pma` flat | `just sec-chipyard`: the pair `itlb` passes by `smtbmc yices`, and its mutant `itlb_mutant` fails. Its map has 60 `port`, 1 `tie`, 54 `free`, 4 `drop`, and 5 `constant` lines. The `tie` line gives `req.prv` the 3 of machine mode. The pair `csr` claims the constant 3 for `status.prv`, and the front end passes `status.prv` to `req.prv`. This link is an argument on paper: no check connects the tie to that claim. The `drop` lines name the faults of a load and a store, which only the data TLB reads | With the reference only. CI does not run it (#673) |
| The faults of each command, each size and offset, the debug module, and the PMP for each privilege, with NA4, NAPOT, and TOR entries | The vectors of [`tlb.si`](../../tests/source/lib/rocket/tlb.si) in both front ends and in Verilator | CI |
| `ae.ld`, `ae.st`, `ma.ld`, and `ma.st` of `TLB()` | Only the vectors of `tlb.si`, until a pair of `DCache` exists. The reference `ITLB` has no such output | CI |
| The checks of the attributes `pp`, `al`, and `aa` for a partial write, a logical AMO, and an arithmetic AMO | Nothing. In `config::ADDRESS_MAP`, each of them is false only in a region where `w` is false, so the check of the write permission already gives the fault. A mutant that removes one of these checks is equal to the module for this map. A test needs `TLB` with another map, thus a map parameter and a wrapper ([issue #1048](https://github.com/zarubaf/silicon/issues/1048), [issue #1059](https://github.com/zarubaf/silicon/issues/1059)) | None |
| `PTW(2)` is equal to the module `PTW` of the Chipyard reference of `TinyRocketConfig`, for each input | `just sec-chipyard`: the pair `ptw` passes by `smtbmc yices`, and its mutant `ptw_mutant` fails. Its map has 173 `port`, 56 `free`, and 103 `drop` lines. The `free` lines of the reference give free values to its clock and to the 4 inputs of `arb`. The `drop` lines name the copies of the fields that the reference does not have | With the reference only. CI does not run it (#673) |
| `PTW(2)` and `PTW(3)`: a field of each kind for each requestor | The vectors of [`ptw.si`](../../tests/source/lib/rocket/ptw.si) and [`ptw_n3.si`](../../tests/source/lib/rocket/ptw_n3.si) in both front ends and in Verilator | CI |

The first proof against the reference ran on the core text of commit `7871d8d4` (#832). The run at `cd354335` covers each change of the core between these two commits.

A change of `lib/rocket/` links to the reference through `rocket_records` and the guard of the set `tests/sec/chipyard/`. `rocket_records` compares the core with the frozen form, and both sides make the children from the text of the package. The guard builds the subject of each pair of the set with no edit. These are the frozen form with its children, and each child with a pair of its own. It fails when the Verilog of one of them differs from the record of the last run of `just sec-chipyard`, and it names the pair. It does not build the package `Rocket`: the table `chain` of the manifest names `rocket_records` as the proof that links it to the frozen form. The map of `library` has the `drop`, `free`, `tie`, and `constant` lines of the map of `rocket_records`. Its `port` lines name the same ports of the subject. Thus the chain compares each output that `library` compares. Thus a change of the core alone needs no new run. A change of a child, of `pmp.si`, of `arbiter.si`, of the function `expand`, or of the frozen form needs one. The record also pins the maps, the pair files, the inventory of the set, and the files of `rocket_records`. A change of one of them needs a new run too. The guard checks that `rocket_records` passes in the normal run. It also checks that the two maps of the chain give the same ports of the subject. Each run of `cargo xtask sec` also checks that each edit of a mutant of the set applies. A change of `lib/base` or `lib/util` that a child uses also trips the guard. So does a change of `silicon build` that changes the emitted Verilog of a subject of the guard. The remedy is a new run with the reference, never an edit of a digest alone. The pairs of the children compare each child with its own frozen form: `csr_records`, `ibuf_records`, `muldiv_records`, `alu_enum`, `breakpoint_records`, and `decode_records`.

### The children and the reference

| Child | Its own proof against its module of the reference | In context: `frozen` and `library` |
| -- | -- | -- |
| `CSRFile` | The pair `csr` of `just sec-chipyard`, with the two clocks tied. The pair `csr_core` with the inputs that the core gives it | Yes, a stand-in by `csr_core` |
| `IBuf` | The pair `ibuf` of `just sec-chipyard` | Yes, a stand-in by `ibuf` |
| `RVCExpander` | The pair `rvc` of `just sec-chipyard` | Yes, inside `ibuf` |
| `MulDiv` | The pair `muldiv` of `just sec-chipyard` | Yes, a stand-in by `muldiv` |
| `RocketALU` | The pair `alu` of `just sec-chipyard` | Yes, a stand-in by `alu` |
| `BreakpointUnit` | The pair `breakpoint` of `just sec-chipyard` | Yes, a stand-in by `breakpoint` |
| The decode and `decode_completed` | None: the reference has no module of the decode. Its logic is inside `Rocket`, and `Rocket` has no child for it. In scratch, Yosys `sat` at `0cb3a489` and `82ae595f`. `decode_records` ties the package to the flat form | Yes, inside the core |
| `PMPChecker` | The pair `pmp` of `just sec-chipyard`, against `PMPChecker_s2` | No: the core has no `PMPChecker` |
| `HellaCacheArbiter` | The pair `arbiter` of `just sec-chipyard` | No: the core has `LLWBArbiter` |

"In context" covers only the inputs that the core drives into the child, not the full interface of the child. A stand-in takes the claim of its proof. The parent proves each input pin of the child and each tie of the proof. The proof makes the output pins equal. Each child with a module of its own in the reference has a pair and a mutant pair in `tests/sec/chipyard/` ([issue #997](https://github.com/zarubaf/silicon/issues/997)). The decode has no such module, so only `frozen` and `library` cover it against the reference. The guard of the set builds the subject of each of these pairs. Thus a change of `pmp.si`, `arbiter.si`, or the module `RVCExpander` trips it too.

## Tests

The tests of the package are the files of [`tests/source/lib/rocket/`](../../tests/source/lib/rocket).

Some vectors depend on the zero start of `run` (ADR 0047): those of the three files `muldiv*.si`, `arbiter.si`, `arbiter_n3.si`, and the four files `csr*.si`. The vectors of the modules with no register come from a model of the RISC-V specification, not from the reference. A cycle model of `MulDiv` gives the vectors of `muldiv_unroll_16_2.si` and `muldiv_unroll_4_3.si`, and a model of the RISC-V `M` extension checks each result. The model also gives the 586 vectors of `muldiv.si`. The vectors of `ibuf.si` come from a model of the behavior of `IBuf`. The vectors of `arbiter.si` and `arbiter_n3.si` come from a model of the behavior of `HellaCacheArbiter`. A model gives the vectors of the four files `csr*.si`. It has the rules of the privileged specification, the debug specification, and the Chisel source. The model has the choices of this configuration. The vectors of `decode.si` come from a model of the Chisel tables and encodings. That model gives 0 for each free column. A model of the AMOs of the RISC-V `A` extension gives the vectors of `amoalu.si` and `amoalu_64.si`. The memory map that Chipyard writes for the configuration gives the vectors of `pma.si`, not the Verilog of the reference. The vectors of `interrupts.si` and `interrupts_23.si` cover each value of the lines. A model of the rules of the upstream TLB without virtual memory gives the vectors of `tlb.si`. It reads the attributes of the memory map and the PMP of the privileged specification. A cycle model of the port of the Chisel source gives the vectors of `scratchpad.si` and `scratchpad_source4.si`, with a model of the data cache as the stimulus. A model of the algorithm of `StoreGen` gives the vectors of `store_mask.si`. The vectors of `core.si` and `core_trap.si` come from an ISA model of RV32IMC in machine mode and debug mode. A change of `lib.si` needs the new digest in `rocket.deps`.

## Open

- No test covers the checks of `pp`, `al`, and `aa` of `TLB`: the address map of the configuration cannot separate them from the check of the write permission. A test needs the map as a parameter of `TLB` and a wrapper ([issue #1048](https://github.com/zarubaf/silicon/issues/1048), [issue #1059](https://github.com/zarubaf/silicon/issues/1059)).
- The interface has three gaps, see [Rules of a port](#rules-of-a-port). These are the features that `TinyRocketConfig` does not have, the second clock of `CSRFile`, and the outputs of the `drop` lines.
- CI runs no pair with the reference, because its text is not in the repository (#673). `just sec-chipyard` runs them on a host with the files.
- `CSRFile` has one clock. The proof ties the two clocks of the reference. With the two clocks free, the pair fails ([issue #719](https://github.com/zarubaf/silicon/issues/719)).
- `IBuf` writes the width of an address as `UInt[32]`, not as `config::XWord` ([issue #929](https://github.com/zarubaf/silicon/issues/929)).
- The decode rows of A and M, the expander, and the instance of `MulDiv` do not read the extension flags of `config.si`. `CSRFile` thus rejects a false flag ([issue #966](https://github.com/zarubaf/silicon/issues/966)).
- The counts of breakpoints and of PMP entries are constants of `config.si`, not parameters of `CSRFile`. Thus no vector test runs at another count ([issue #968](https://github.com/zarubaf/silicon/issues/968)).
- The time of `smtbmc yices` on the pairs of `Rocket` changes much for small changes of the structure ([issue #978](https://github.com/zarubaf/silicon/issues/978)).
- The `TODO` lines of `core.si` name the gaps of the language that make its text longer: #785 and #924.
- The vectors of `ibuf.si` and `arbiter.si` keep the flat names, and a wrapper maps them to the records.
- CI runs no pair of `Rocket` with the reference (#673). It checks only the guard of `tests/sec/chipyard/` and the edits of its mutants. After a change of `core.si`, the recorded lines of `library` and of the mutants of the core can be stale. Then the claim for the package `Rocket` rests on the chain through `rocket_records`. The vectors of the core check the end state of a program, not the cycle of each instruction.
