// `divide_guard` with a mutant remainder: a quotient in its place.
module divide_guard_mutant(input clock, input reset, input [3:0] x, input [3:0] y,
  output [3:0] q, output [3:0] m);
  assign q = y == 4'h0 ? 4'h0 : x / y;
  assign m = y == 4'h0 ? x : x / y;
endmodule
