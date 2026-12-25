// `mode_x.sv` with a fixed value in place of the `x`.
module mode(input clock, input reset, input flip, input [3:0] d, output [3:0] q);
  reg mode;
  always @(posedge clock) mode <= reset ? 1'b0 : mode ^ flip;
  assign q = mode & ~reset ? 4'b0110 : d;
endmodule
