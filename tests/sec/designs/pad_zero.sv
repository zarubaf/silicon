// `pad_x.sv` with 0 in place of the `x`.
module pad(input clock, input reset, input sel, input [3:0] d, output [3:0] q);
  assign q = sel ? d : 4'b0000;
endmodule
