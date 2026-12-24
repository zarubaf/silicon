// A mutant of `pad_zero.sv`: 1 in place of 0.
module pad(input clock, input reset, input sel, input [3:0] d, output [3:0] q);
  assign q = sel ? d : 4'b0001;
endmodule
