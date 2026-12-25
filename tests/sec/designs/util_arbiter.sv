// Two arbiters of three inputs with the rules of the `Arbiter` and the `RRArbiter` of Chisel. The
// input `i` is ready when the output is ready and no valid input comes before `i` in the order of
// the arbiter. With no valid input, `chosen` is 2.

// The valid input with the lowest index wins. With MUTANT 1, the ready of the input 1 also reads
// its own valid.
module util_priority #(parameter MUTANT = 0) (
  input clock, input reset,
  input in0_valid, input [7:0] in0_data,
  input in1_valid, input [7:0] in1_data,
  input in2_valid, input [7:0] in2_data,
  input out_ready,
  output in0_ready, output in1_ready, output in2_ready,
  output out_valid, output [7:0] out_data, output [1:0] chosen
);
  assign chosen = in0_valid ? 2'd0 : in1_valid ? 2'd1 : 2'd2;
  assign out_data = in0_valid ? in0_data : in1_valid ? in1_data : in2_data;
  assign out_valid = in0_valid | in1_valid | in2_valid;
  assign in0_ready = out_ready;
  assign in1_ready = out_ready & ~in0_valid & (MUTANT != 1 | in1_valid);
  assign in2_ready = out_ready & ~in0_valid & ~in1_valid;
endmodule

// The search starts after `last`, the input of the last transfer, and goes round to the input 0.
// `last` has no reset, as the register of the last grant of the Chisel `RRArbiter`. With MUTANT
// 1, the reset sets `last` to 0.
module util_round_robin #(parameter MUTANT = 0) (
  input clock, input reset,
  input in0_valid, input [7:0] in0_data,
  input in1_valid, input [7:0] in1_data,
  input in2_valid, input [7:0] in2_data,
  input out_ready,
  output in0_ready, output in1_ready, output in2_ready,
  output out_valid, output [7:0] out_data, output reg [1:0] chosen
);
  reg [1:0] last;
  // The valid inputs after `last`. The input 0 never comes after `last`.
  wire after1 = in1_valid & (last == 2'd0);
  wire after2 = in2_valid & (last <= 2'd1);
  wire any_after = after1 | after2;
  always @* begin
    if (after1) chosen = 2'd1;
    else if (after2) chosen = 2'd2;
    else if (in0_valid) chosen = 2'd0;
    else if (in1_valid) chosen = 2'd1;
    else chosen = 2'd2;
  end
  assign out_valid = in0_valid | in1_valid | in2_valid;
  assign out_data = chosen == 2'd0 ? in0_data : chosen == 2'd1 ? in1_data : in2_data;
  assign in0_ready = out_ready & ~any_after;
  assign in1_ready = out_ready & (last == 2'd0 | ~any_after & ~in0_valid);
  assign in2_ready = out_ready & (last <= 2'd1 ? ~after1 : ~in0_valid & ~in1_valid);
  always @(posedge clock)
    if (MUTANT == 1 && reset) last <= 2'd0;
    else if (out_ready & out_valid) last <= chosen;
endmodule

// The tops of the pairs `util_*_arbiter*`.
`define UTIL_ARBITER_TOP(name, kind, mutant) \
module name ( \
  input clock, input reset, \
  input in0_valid, input [7:0] in0_data, \
  input in1_valid, input [7:0] in1_data, \
  input in2_valid, input [7:0] in2_data, \
  input out_ready, \
  output in0_ready, output in1_ready, output in2_ready, \
  output out_valid, output [7:0] out_data, output [1:0] chosen \
); \
  kind #(.MUTANT(mutant)) u (.*); \
endmodule
`UTIL_ARBITER_TOP(util_priority_arbiter, util_priority, 0)
`UTIL_ARBITER_TOP(util_priority_arbiter_mutant, util_priority, 1)
`UTIL_ARBITER_TOP(util_round_robin_arbiter, util_round_robin, 0)
`UTIL_ARBITER_TOP(util_round_robin_arbiter_mutant, util_round_robin, 1)
