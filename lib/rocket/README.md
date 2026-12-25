# The package `rocket`

`rocket` holds modules of the Rocket core of Chipyard, ported to Silicon:

- `MulDiv`, the multiplier and divider of the core
- `RocketALU`, its integer ALU
- `BreakpointUnit`, its hardware breakpoints
- `RVCExpander`, the expander of its compressed instructions
- `PMPChecker`, its check of the physical memory protection (PMP)
- `IBuf`, its instruction buffer
- `HellaCacheArbiter`, the arbiter of its data cache

The package is one file of Silicon source, [`lib.si`](lib.si). It uses the package [`base`](../base/README.md). Each module is a port of the algorithm of a public Chisel source of [Rocket Chip](https://github.com/chipsalliance/rocket-chip), at commit `ece7b9ad544b07df39cd13b6fd7236562a26355d`. Chipyard commit `a7946ede` pins that commit. A port keeps the registers, their names, the encodings, the steps, and the rules of its upstream file. Thus each port is a derived work, and it keeps the licenses of its upstream file:

| Module | Upstream file | License files of its header | SPDX expression |
| -- | -- | -- | -- |
| `MulDiv` | `src/main/scala/rocket/Multiplier.scala` | `LICENSE.Berkeley`, `LICENSE.SiFive` | `Apache-2.0 AND BSD-3-Clause` |
| `RocketALU` | `src/main/scala/rocket/ALU.scala` | `LICENSE.SiFive`, `LICENSE.Berkeley` | `Apache-2.0 AND BSD-3-Clause` |
| `BreakpointUnit` | `src/main/scala/rocket/Breakpoint.scala` | `LICENSE.SiFive` | `Apache-2.0` |
| `RVCExpander` | `src/main/scala/rocket/RVC.scala` | `LICENSE.SiFive` | `Apache-2.0` |
| `PMPChecker` | `src/main/scala/rocket/PMP.scala` | `LICENSE.SiFive` | `Apache-2.0` |
| `IBuf` | `src/main/scala/rocket/IBuf.scala` | `LICENSE.SiFive` | `Apache-2.0` |
| `HellaCacheArbiter` | `src/main/scala/rocket/HellaCacheArbiter.scala` | `LICENSE.Berkeley`, `LICENSE.SiFive` | `Apache-2.0 AND BSD-3-Clause` |

A package is one file, so `lib.si` has the union of the expressions: `Apache-2.0 AND BSD-3-Clause`. Each section of `lib.si` names its upstream file and the license of that file. [`../NOTICE`](../NOTICE) holds the two license texts.

No text of the Verilog that Chipyard generates is in this repository ([issue #673](https://github.com/zarubaf/silicon/issues/673)).

The version is 0.1.0. The contract of a module can change until the version 1.0.

## Rules of a port

A port keeps four things of its Rocket module (the Chipyard equivalence design, section 13, decision 5):

- The module border: the same inputs and outputs, with the same widths.
- The port names, for example `io_req_bits_in1`. Thus `cargo xtask sec` can pair each port by its name.
- The registers: the same registers with the same widths and the same encoding. Thus a `shared` line of a register map can pair each register with its partner.
- The instance names of the children, for example `exp` in `IBuf`.

A register of the Rocket module without a reset has no reset value in the port (`= _`).

A library module has the full interface of its Chisel module for the parameters of this configuration. `firtool` removes the ports that no module reads and the inputs that the parent drives with a constant. A proof wrapper ties each such input as the parent of the reference does. The section of each module lists these ties.

The modules before `HellaCacheArbiter` do not meet this rule yet. Each keeps the border of the reference, and [issue #813](https://github.com/zarubaf/silicon/issues/813) lists what each lacks:

| Module | Missing ports |
| -- | -- |
| `MulDiv` | `io_req_bits_dw` |
| `RocketALU` | `io_dw` |
| `BreakpointUnit` | The privilege and the other `io_status` fields, the bits `chain`, `m`, `h`, `s`, `u`, `textra`, the contexts, `io_bpwatch_*` |
| `RVCExpander` | `io_ill`, `io_out_rs3` |
| `PMPChecker` | `io_size` |
| `IBuf` | `io_imem_bits_btb_*`, `io_imem_bits_mask`, `io_btb_resp_*`, `io_inst_0_bits_inst_rs3` |

## Use

Name the package and the package `base` in the dependency map of your design. [`../rocket.deps`](../rocket.deps) is the map that the tests use. The root imports the package and makes an instance:

```text
import rocket as r;
module Core() {
    instance m = r::MulDiv();
}
```

## `MulDiv`

`MulDiv` has the configuration of `TinyRocketConfig`:

| Parameter | Value |
| -- | -- |
| Width of an operand | 32 bits |
| Multiplier bits in each multiply step | 8, thus 4 steps |
| Quotient bits in each divide step | 1, thus 33 steps |
| Early end of a multiply or a divide | None |

The ports:

| Port | Direction | Width | Meaning |
| -- | -- | -- | -- |
| `io_req_valid`, `io_req_ready` | In, out | 1, 1 | The request channel. The unit is ready only when it has no operation |
| `io_req_bits_fn` | In | 5 | The operation. The unit reads only the bits 0 to 2 |
| `io_req_bits_in1`, `io_req_bits_in2` | In | 32, 32 | The operands |
| `io_req_bits_tag` | In | 5 | A tag that the response gives back |
| `io_kill` | In | 1 | Stops the operation, and the unit becomes ready |
| `io_resp_valid`, `io_resp_ready` | Out, in | 1, 1 | The response channel. The response stays until `io_resp_ready` is true |
| `io_resp_bits_data`, `io_resp_bits_tag` | Out | 32, 5 | The result and the tag of the request |

The operations have the numbers of the Rocket ALU:

| `fn` bits 0 to 2 | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 |
| -- | -- | -- | -- | -- | -- | -- | -- | -- |
| Operation | `MUL` | `MULH` | `MULHSU` | `MULHU` | `DIV` | `DIVU` | `REM` | `REMU` |

The results are the results of the RISC-V `M` extension. A divide by zero gives all ones, and a remainder by zero gives the dividend. The signed divide of the most negative value by -1 gives the dividend, and its remainder is 0.

The response is valid 5 cycles after the request for a multiply. For a divide, it is valid 34 cycles after the request. A negative operand of a signed divide adds one cycle, and a negative result adds one more cycle.

The register `state` resets to the state `Ready`. The other registers have no reset value, as in the Rocket module. Thus `io_resp_bits_data` and `io_resp_bits_tag` show a free start value until the first operation.

## `RocketALU`

`RocketALU` has the configuration of `TinyRocketConfig`: words of 32 bits, and none of the extensions `Zbb`, `Zbs`, and `Zicond`. It has no register. The Chisel input `io_dw` (the word width) is not a port, because the reference has no such port at 32 bits.

| Port | Direction | Width | Meaning |
| -- | -- | -- | -- |
| `io_fn` | In | 5 | The function code |
| `io_in1`, `io_in2` | In | 32, 32 | The operands |
| `io_out` | Out | 32 | The result |
| `io_adder_out` | Out | 32 | `in1 + in2`, or `in1 - in2` when the bit 3 of `io_fn` is set |
| `io_cmp_out` | Out | 1 | The result of a compare for a branch |

The function codes are those of the Chisel object `ALU`. The shift count is the low 5 bits of `io_in2`.

| Code | Name | `io_out` |
| -- | -- | -- |
| 0 | `ADD` | `in1 + in2` |
| 1 | `SL` | `in1` shifted left |
| 4 | `XOR` | The XOR of the operands |
| 5 | `SR` | `in1` shifted right, with zeros |
| 6 | `OR` | The OR of the operands |
| 7 | `AND` | The AND of the operands |
| 10 | `SUB` | `in1 - in2` |
| 11 | `SRA` | `in1` shifted right, with copies of the sign bit |
| 12, 13 | `SLT`, `SGE` | 1 when `in1 < in2` as signed values, else 0 |
| 14, 15 | `SLTU`, `SGEU` | 1 when `in1 < in2` as unsigned values, else 0 |
| 19 | `BEXT` | `in1` shifted right, with zeros. Without `Zbs`, the Chisel source gives no mask |
| 24, 25, 26 | `ANDN`, `ORN`, `XNOR` | The AND, the OR, and the XOR of `in1` and the inverse of `in2` |
| Each other code |  | 0 |

`io_cmp_out` is the equality of the operands when the bit 3 of `io_fn` is clear, and the less-than when it is set. The bit 1 selects the unsigned less-than, and the bit 0 inverts the result. Thus the codes 2, 3, and 12 to 15 give the branch conditions `BEQ`, `BNE`, `BLT`, `BGE`, `BLTU`, and `BGEU`. For `SGE` and `SGEU`, `io_out` gives the less-than, not its inverse, as the Chisel source does.

## `BreakpointUnit`

`BreakpointUnit` has the configuration of `TinyRocketConfig`: one breakpoint, one action bit, and no context match. It has no register. The reference has no port for the privilege bits `m`, `h`, `s`, and `u`, the privilege level, the chain bit, the context, and the outputs `bpwatch`. Thus the port has none of them.

| Port | Direction | Width | Meaning |
| -- | -- | -- | -- |
| `io_status_debug` | In | 1 | The hart is in debug mode |
| `io_bp_0_control_action` | In | 1 | 0: a breakpoint exception. 1: an entry into debug mode |
| `io_bp_0_control_tmatch` | In | 2 | The match mode, see below |
| `io_bp_0_control_x`, `io_bp_0_control_w`, `io_bp_0_control_r` | In | 1 each | The breakpoint watches an instruction fetch, a store, or a load |
| `io_bp_0_address` | In | 32 | The address of the breakpoint |
| `io_pc`, `io_ea` | In | 32, 32 | The fetch address and the address of the load or the store |
| `io_xcpt_if`, `io_xcpt_ld`, `io_xcpt_st` | Out | 1 each | A breakpoint exception on a fetch, a load, or a store |
| `io_debug_if`, `io_debug_ld`, `io_debug_st` | Out | 1 each | An entry into debug mode on a fetch, a load, or a store |

| `tmatch` | An address `a` matches when |
| -- | -- |
| 0 | `a` is equal to the address of the breakpoint |
| 1 | `a` is in the naturally aligned range of the address (NAPOT). Each 1 bit at the low end of the address doubles the range, up to 16 bytes |
| 2 | `a` is at or above the address |
| 3 | `a` is below the address |

A breakpoint fires when the hart is not in debug mode, the bit of the access kind is set, and the address matches. A fetch compares `io_pc`, and a load or a store compares `io_ea`. The action selects the output: `io_xcpt_*` for 0, `io_debug_*` for 1.

## `RVCExpander`

`RVCExpander` has the configuration of `TinyRocketConfig`: RV32 with the extension `C`. It has no register. C.MV expands to an ADD, as the Chisel parameter `useAddiForMv` is false. The reference has no port for the illegal flag `io_ill` and the field `io_out_rs3`. Thus the port has none of them.

| Port | Direction | Width | Meaning |
| -- | -- | -- | -- |
| `io_in` | In | 32 | An instruction. A compressed instruction is in the low 16 bits |
| `io_out_bits` | Out | 32 | The 32-bit instruction |
| `io_out_rd`, `io_out_rs1`, `io_out_rs2` | Out | 5 each | The register fields, see below |
| `io_rvc` | Out | 1 | 1 for a compressed instruction: the bits 1 and 0 of `io_in` are not both 1 |

A 32-bit instruction passes through, with the fields of its bits 11 to 7, 19 to 15, and 24 to 20. A compressed instruction expands to its 32-bit form, and the high 16 bits of `io_in` have no effect. A reserved code expands to a 32-bit code that is no instruction of RV32IMAC:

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

`io_out_rd`, `io_out_rs1`, and `io_out_rs2` give the registers that the instruction uses. A field that the instruction does not use shows a field of the compressed code, as in the Chisel source. Here `rs1'` and `rs2'` are the registers `x8` to `x15` of the bits 9 to 7 and 4 to 2:

| Quadrant | `io_out_rd` | `io_out_rs1` | `io_out_rs2` |
| -- | -- | -- | -- |
| 0 | `rs2'` | `rs1'`, and `x2` for C.ADDI4SPN | `rs2'` |
| 1 | The bits 11 to 7. `x1` for C.JAL, `rs1'` for the arithmetic group and C.BEQZ, `x0` for C.J and C.BNEZ | The bits 11 to 7. `x0` for C.LI, `rs1'` for the arithmetic group, C.J, C.BEQZ, and C.BNEZ | `rs2'`, and `x0` for C.BEQZ and C.BNEZ |
| 2 | The bits 11 to 7. `x0` for C.JR, `x1` for C.JALR and C.EBREAK | `x2` for the loads and stores of the stack, `x0` for C.MV, else the bits 11 to 7 | The bits 6 to 2 |

## `PMPChecker`

`PMPChecker` has the configuration of `TinyRocketConfig`. The reference has one copy of it, `PMPChecker_s2`, and both the instruction TLB and the data TLB use it. It has no register.

| Parameter | Value |
| -- | -- |
| PMP entries | 8 |
| Granularity | 4 bytes, so NA4 is a valid mode |
| Physical address | 32 bits |
| Largest access | 4 bytes |

| Port | Direction | Width | Meaning |
| -- | -- | -- | -- |
| `io_prv` | In | 2 | The privilege mode of the access: 0 user, 1 supervisor, 3 machine |
| `io_pmp_N_cfg_l`, `io_pmp_N_cfg_a`, `io_pmp_N_cfg_x`, `io_pmp_N_cfg_w`, `io_pmp_N_cfg_r` | In | 1, 2, 1, 1, 1 | The fields L, A, X, W, and R of `pmpNcfg`, for N from 0 to 7 |
| `io_pmp_N_addr` | In | 30 | `pmpaddrN`: the bits 31 to 2 of an address |
| `io_pmp_N_mask` | In | 32 | The mask of a NA4 or NAPOT region: a 1 for each address bit inside the region. The CSR file computes it from `pmpaddrN`, and the checker trusts it |
| `io_addr` | In | 32 | The physical address of the access |
| `io_r`, `io_w`, `io_x` | Out | 1 each | The access may read, write, or execute |

The Chisel class has an input for the size of the access. The reference has no such port, because with this granularity and this largest access the size has no effect. Thus the port has none.

The entry with the lowest number that matches the address gives the permissions:

| `a` | Mode | An address `y` matches when |
| -- | -- | -- |
| 0 | OFF | Never |
| 1 | TOR | `4 * pmpaddr(N-1) <= y < 4 * pmpaddrN`, with the lower bound 0 for the entry 0 |
| 2, 3 | NA4, NAPOT | `y` equals `4 * pmpaddrN` in each bit that the mask does not cover |

Machine mode may do each access that an entry without the lock bit L matches. A locked entry also binds machine mode. When no entry matches, machine mode may do each access, and the other modes may do none.

The Chisel source departs from the RISC-V privileged specification in one place. The specification reserves the privilege 2. The checker takes it as machine mode, because it compares the privilege with the supervisor mode.

The checker has no input for the size of the access. The proof covers the function from the privilege, the 8 entries with their masks, and the address to `io_r`, `io_w`, and `io_x`. An aligned access of at most 4 bytes is in one region of 4 bytes or in none. For such an access, this function gives the result of the specification.

The checker gives the permission bits as they come, also the reserved value of W without R.

## `IBuf`

`IBuf` has the configuration of `TinyRocketConfig`. A fetch word of 32 bits has two parcels of 16 bits. The core takes one instruction in each cycle, and the front end has no branch target buffer. The child `exp` is the `RVCExpander` of this package. The reference has no port for the BTB fields of the fetch response and the output `io_btb_resp`. It has no port for `io_imem_bits_mask` and `io_inst_0_bits_inst_rs3` either. Thus the port has none of them. The register of the BTB response is not in the reference either.

| Port | Direction | Width | Meaning |
| -- | -- | -- | -- |
| `io_imem_valid`, `io_imem_ready` | In, out | 1, 1 | The fetch response channel. The buffer takes a word only when at most one parcel of it is left after this cycle |
| `io_imem_bits_pc`, `io_imem_bits_data` | In | 32, 32 | The address of the first parcel and the fetch word. With the bit 1 of the address set, only the upper parcel is valid |
| `io_imem_bits_xcpt_pf_inst`, `io_imem_bits_xcpt_gf_inst`, `io_imem_bits_xcpt_ae_inst` | In | 1 each | A page fault, a guest page fault, or an access fault of the fetch |
| `io_imem_bits_replay` | In | 1 | The front end must fetch the word again |
| `io_kill` | In | 1 | Empties the buffer |
| `io_pc` | Out | 32 | The address of the instruction |
| `io_inst_0_valid`, `io_inst_0_ready` | Out, in | 1, 1 | The instruction channel to the core |
| `io_inst_0_bits_xcpt0_*`, `io_inst_0_bits_xcpt1_*` | Out | 1 each | The fetch exceptions of the first parcel, and of the second parcel of an instruction of 32 bits |
| `io_inst_0_bits_replay` | Out | 1 | A parcel of the instruction needs a replay |
| `io_inst_0_bits_rvc` | Out | 1 | 1 for a compressed instruction |
| `io_inst_0_bits_inst_bits`, `io_inst_0_bits_inst_rd`, `io_inst_0_bits_inst_rs1`, `io_inst_0_bits_inst_rs2` | Out | 32, 5, 5, 5 | The 32-bit form and the register fields, from `exp` |
| `io_inst_0_bits_raw` | Out | 32 | The instruction before the expansion |

The buffer keeps at most one parcel. It keeps the upper parcel of a fetch word when the core takes all other parcels of the word in this cycle. Thus an instruction of 32 bits that starts at the upper parcel waits for the next word. A compressed instruction in the upper parcel goes to the core in the next cycle. The registers:

| Register | Width | Reset | Meaning |
| -- | -- | -- | -- |
| `nBufValid` | 1 | 0 | The number of kept parcels |
| `buf_pc` | 32 | None | The address of the kept parcel |
| `buf_data` | 32 | None | The kept parcel in the bits 15 to 0. The bits 31 to 16 are 0 after the first write |
| `buf_xcpt_pf_inst`, `buf_xcpt_gf_inst`, `buf_xcpt_ae_inst` | 1 each | None | The fetch exceptions of the kept parcel |
| `buf_replay` | 1 | None | The replay flag of the kept parcel |

The Chisel source is general in the number of parcels of a fetch word. The port has the logic of two parcels only. The shift of the parcels is a choice of two halves, and the kept parcel is always the upper one.

A replayed kept parcel goes to the core as an instruction. This is also true for the first half of an instruction of 32 bits with no second half. The replay flag then tells the core to fetch again. The buffer has no rule of the RISC-V specification, so it has no departure from it.

## `HellaCacheArbiter`

`HellaCacheArbiter` has the configuration of `TinyRocketConfig`: two requestors of the data cache and words of 32 bits. Cache tags have 7 bits, and there is no virtual memory and no separate uncached response. The requestor 0 is the core, and the requestor 1 is the scratchpad port of the tile. The module has the full interface of the Chisel class: the ports `io_requestor_0_*`, `io_requestor_1_*`, and `io_mem_*` with each field of `HellaCacheIO`.

The rules:

- The core wins. The scratchpad port is ready only when the cache is ready and the core does not request.
- The cache tag is the tag of the requestor with the number of the requestor in the low bit. The 7-bit tag of the requestor loses its top bit.
- The registers `s1_id` and `s2_id` hold the requestor of the request of one and two cycles ago. The kill and the data of stage 1 come from the requestor of `s1_id`. The kill of stage 2 comes from the requestor of `s2_id`, and the nack of stage 2 goes to it.
- A response goes to the requestor of the low bit of its tag. Each requestor gets the tag without that bit.
- Each requestor gets the other signals of the cache.

The two registers have no reset, as in the reference. The module reads no reset, and the reference has no reset input.

The reference has fewer ports. The proof wrapper ties these inputs as the parent of the reference does:

| Input | Core (requestor 0) | Scratchpad port (requestor 1) |
| -- | -- | -- |
| `req_bits_tag` | The input | 0 |
| `req_bits_signed`, `req_bits_dv` | The inputs | 0 |
| `req_bits_dprv` | 3 | 0 |
| `req_bits_no_xcpt` | 0 | 1 |
| `s1_data_mask` | 0 | The input |

The wrapper ties each other input that the reference does not have to 0. Such an input reaches no output of the reference, and the proof confirms this.

## What is proven, and where

| Claim | Evidence | Where |
| -- | -- | -- |
| `MulDiv` is equal to the module `MulDiv` of the Chipyard reference of `TinyRocketConfig`, in each cycle from the reset on | `cargo xtask sec`: `PASS` by `smtbmc yices` in 1.2 s, with a `shared` line for each of the 8 registers (116 bits) | A run in scratch, reported on [issue #666](https://github.com/zarubaf/silicon/issues/666). The reference text is not in the repository (#673), so CI does not repeat it |
| The results of each operation, a divide by zero, an overflow, a wait for `io_resp_ready`, and a kill | The vectors of [`muldiv.si`](../../tests/source/lib/rocket/muldiv.si) in both front ends and in Verilator | CI |
| The register map of the port finds a change of behavior | `muldiv_self` passes, and `muldiv_mutant` fails | CI, `tests/sec/` |
| `RocketALU` is equal to the module `RocketALU` of the Chipyard reference of `TinyRocketConfig`, in each cycle | `cargo xtask sec`: `PASS` by `smtbmc yices` in 0.7 s, with one step in each cycle and with steps. The module has no register. The tool needs a clock input, so each side is in a wrapper with a clock and a reset that the module does not read. 13 mutants of the port fail | A run in scratch, reported on [issue #678](https://github.com/zarubaf/silicon/issues/678). The reference text is not in the repository (#673), so CI does not repeat it |
| The results of the 32 function codes, the adder carry, the shifts, and the signed and unsigned compares | The vectors of [`alu.si`](../../tests/source/lib/rocket/alu.si) in both front ends and in Verilator | CI |
| The pair of the module finds a change of behavior | `alu_self` passes, and `alu_mutant` fails | CI, `tests/sec/` |
| `BreakpointUnit` is equal to the module `BreakpointUnit` of the Chipyard reference of `TinyRocketConfig`, in each cycle | `cargo xtask sec`: `PASS` by `smtbmc yices` in 0.7 s, with one step in each cycle and with steps. The module has no register. The tool needs a clock input, so each side is in a wrapper with a clock and a reset that the module does not read. 10 mutants of the port fail | A run in scratch, reported on [issue #678](https://github.com/zarubaf/silicon/issues/678). The reference text is not in the repository (#673), so CI does not repeat it |
| The results of each match mode, each kind bit, each action, and debug mode | The vectors of [`breakpoint.si`](../../tests/source/lib/rocket/breakpoint.si) in both front ends and in Verilator | CI |
| The pair of the module finds a change of behavior | `breakpoint_self` passes, and `breakpoint_mutant` fails | CI, `tests/sec/` |
| `RVCExpander` is equal to the module `RVCExpander` of the Chipyard reference of `TinyRocketConfig`, in each cycle | `cargo xtask sec`: `PASS` by `smtbmc yices` in 1.2 s, with one step in each cycle and with steps. The module has no register. The tool needs a clock input, so each side is in a wrapper with a clock and a reset that the module does not read. 13 mutants of the port fail | A run in scratch, reported on [issue #678](https://github.com/zarubaf/silicon/issues/678). The reference text is not in the repository (#673), so CI does not repeat it |
| The results of each instruction of RV32C, each reserved code, and the 32-bit instructions | The vectors of [`rvc.si`](../../tests/source/lib/rocket/rvc.si) in both front ends and in Verilator | CI |
| The pair of the module finds a change of behavior | `rvc_self` passes, and `rvc_mutant` fails | CI, `tests/sec/` |
| `PMPChecker` is equal to the module `PMPChecker_s2` of the Chipyard reference of `TinyRocketConfig`, in each cycle | `cargo xtask sec`: `PASS` by `smtbmc yices` in 0.7 s, with one step in each cycle and with steps. The module has no register. The tool needs a clock input, so each side is in a wrapper with a clock and a reset that the module does not read. 12 mutants of the port fail | A run in scratch, reported on [issue #678](https://github.com/zarubaf/silicon/issues/678). The reference text is not in the repository (#673), so CI does not repeat it |
| The four modes, the borders of a region, the priority, the lock bit, the permissions, and the defaults | The vectors of [`pmp.si`](../../tests/source/lib/rocket/pmp.si) in both front ends and in Verilator | CI |
| The pair of the module finds a change of behavior | `pmp_self` passes, and `pmp_mutant` fails | CI, `tests/sec/` |
| `IBuf` with its child `exp` is equal to the module `IBuf` of the Chipyard reference of `TinyRocketConfig`, in each cycle from the reset on | `cargo xtask sec`: `PASS` by `smtbmc yices` in 1.6 s, with one step in each cycle and with steps. A `shared` line pairs each of the 7 registers (69 bits). The child is flat on both sides. 14 mutants of the port fail | A run in scratch, reported on [issue #678](https://github.com/zarubaf/silicon/issues/678). The reference text is not in the repository (#673), so CI does not repeat it |
| Each kind of instruction, back-pressure, a kill, the exceptions, and the replays | The vectors of [`ibuf.si`](../../tests/source/lib/rocket/ibuf.si) in both front ends and in Verilator | CI |
| The register map of the port finds a change of behavior | `ibuf_self` passes, and `ibuf_mutant` fails | CI, `tests/sec/` |
| `HellaCacheArbiter` is equal to the module `HellaCacheArbiter` of the Chipyard reference of `TinyRocketConfig`, in each cycle | `cargo xtask sec`: `PASS` by `smtbmc yices` in 0.9 s, with one step in each cycle and with steps. A `shared` line pairs each of the 2 registers (2 bits). The Silicon side is the wrapper with the ties above. The tool needs a reset input on both sides, so the reference is in a wrapper with a reset that it does not read. 12 mutants of the port fail | A run in scratch, reported on [issue #678](https://github.com/zarubaf/silicon/issues/678). The reference text is not in the repository (#673), so CI does not repeat it |
| The priority, the tags, the signals of stages 1 and 2, and the responses | The vectors of [`arbiter.si`](../../tests/source/lib/rocket/arbiter.si) in both front ends and in Verilator | CI |
| The register map of the port finds a change of behavior | `arbiter_self` passes, and `arbiter_mutant` fails | CI, `tests/sec/` |

## Tests

The tests of the package are the files of [`tests/source/lib/rocket/`](../../tests/source/lib/rocket). The vectors of `muldiv.si` and `arbiter.si` depend on the zero start of `run` (ADR 0047). The vectors of the modules with no register come from a model of the RISC-V specification, not from the reference. The vectors of `ibuf.si` and `arbiter.si` come from models of the behavior of the two modules. A change of `lib.si` needs the new digest in `rocket.deps`.

## Open

- The modules before `HellaCacheArbiter` keep the border of the reference, not the full interface ([issue #813](https://github.com/zarubaf/silicon/issues/813)).
- CI repeats no proof against the reference, because its text is not in the repository (#673).
