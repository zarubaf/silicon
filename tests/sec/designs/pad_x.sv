// An `x` constant where the select is 0.
module pad(input clock, input reset, input sel, input [3:0] d, output [3:0] q);
  assign q = sel ? d : 4'bx;
endmodule
