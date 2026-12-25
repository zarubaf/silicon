// An `x` that reaches the output only after the input `flip` sets `mode`. In
// a reset cycle, the output is `d`.
module mode(input clock, input reset, input flip, input [3:0] d, output [3:0] q);
  reg mode;
  always @(posedge clock) mode <= reset ? 1'b0 : mode ^ flip;
  assign q = mode & ~reset ? 4'bx : d;
endmodule
