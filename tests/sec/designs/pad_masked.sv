// The `x` of `pad_x.sv`, with a mask that clears it.
module pad(input clock, input reset, input sel, input [3:0] d, output [3:0] q);
  assign q = (sel ? d : 4'bx) & {4{sel}};
endmodule
