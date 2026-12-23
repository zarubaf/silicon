// `divide` with the values that the engines give a divisor of 0.
module divide_ones(input clock, input reset, input [3:0] x, input [3:0] y, output [3:0] q, output [3:0] m);
  assign q = y == 4'h0 ? 4'hf : x / y;
  assign m = y == 4'h0 ? x : x % y;
endmodule
