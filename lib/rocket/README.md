# The package `rocket`

`rocket` holds modules of the Rocket core of Chipyard, ported to Silicon. The first module is `MulDiv`, the multiplier and divider of the core.

The package is one file of Silicon source, [`lib.si`](lib.si). It uses the package [`base`](../base/README.md). `MulDiv` is a port of the algorithm of the public Chisel source `src/main/scala/rocket/Multiplier.scala` of [Rocket Chip](https://github.com/chipsalliance/rocket-chip), at commit `ece7b9ad544b07df39cd13b6fd7236562a26355d`. Chipyard commit `a7946ede` pins that commit. The port keeps the registers, their names, the state encoding, the steps, and the rules of that file. Thus it is a derived work, and `lib.si` keeps the licenses of the upstream file: `Apache-2.0 AND BSD-3-Clause`. [`../NOTICE`](../NOTICE) holds the two license texts.

No text of the Verilog that Chipyard generates is in this repository ([issue #673](https://github.com/zarubaf/silicon/issues/673)).

The version is 0.1.0. The contract of a module can change until the version 1.0.

## Rules of a port

A port keeps three things of its Rocket module (the Chipyard equivalence design, section 13, decision 5):

- The module border: the same inputs and outputs, with the same widths.
- The port names, for example `io_req_bits_in1`. Thus `cargo xtask sec` can pair each port by its name.
- The registers: the same registers with the same widths and the same encoding. Thus a `shared` line of a register map can pair each register with its partner.

A register of the Rocket module without a reset has no reset value in the port (`= _`).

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

## What is proven, and where

| Claim | Evidence | Where |
| -- | -- | -- |
| `MulDiv` is equal to the module `MulDiv` of the Chipyard reference of `TinyRocketConfig`, in each cycle from the reset on | `cargo xtask sec`: `PASS` by `smtbmc yices` in 1.2 s, with a `shared` line for each of the 8 registers (116 bits) | A run in scratch, reported on [issue #666](https://github.com/zarubaf/silicon/issues/666). The reference text is not in the repository (#673), so CI does not repeat it |
| The results of each operation, a divide by zero, an overflow, a wait for `io_resp_ready`, and a kill | The vectors of [`muldiv.si`](../../tests/source/lib/rocket/muldiv.si) in both front ends and in Verilator | CI |
| The register map of the port finds a change of behavior | `muldiv_self` passes, and `muldiv_mutant` fails | CI, `tests/sec/` |

## Tests

The tests of the package are the files of [`tests/source/lib/rocket/`](../../tests/source/lib/rocket). The vectors depend on the zero start of `run` (ADR 0047). A change of `lib.si` needs the new digest in `rocket.deps`.
