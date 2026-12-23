// A division by a constant that is not 0.
module divide3(input clock, input reset, input [3:0] x, output [3:0] q);
  assign q = x / 4'd3;
endmodule
