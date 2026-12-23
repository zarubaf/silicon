// A division and a remainder: both are `x` for a divisor of 0.
module divide(input clock, input reset, input [3:0] x, input [3:0] y, output [3:0] q, output [3:0] m);
  assign q = x / y;
  assign m = x % y;
endmodule
