// An accumulator with the reset value 0, and three variants of it. Each
// variant differs from `accumulate` in one part: the next value, the reset
// value, or the output in a reset cycle.
module accumulate(input clock, input reset, input [3:0] d, output [3:0] q);
  reg [3:0] r;
  always_ff @(posedge clock) r <= reset ? 4'h0 : r + d;
  assign q = r;
endmodule

module accumulate_sub(input clock, input reset, input [3:0] d, output [3:0] q);
  reg [3:0] r;
  always_ff @(posedge clock) r <= reset ? 4'h0 : r - d;
  assign q = r;
endmodule

module accumulate_one(input clock, input reset, input [3:0] d, output [3:0] q);
  reg [3:0] r;
  always_ff @(posedge clock) r <= reset ? 4'h1 : r + d;
  assign q = r;
endmodule

module accumulate_quiet(input clock, input reset, input [3:0] d, output [3:0] q);
  reg [3:0] r;
  always_ff @(posedge clock) r <= reset ? 4'h0 : r + d;
  assign q = reset ? 4'h0 : r;
endmodule
