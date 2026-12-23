// A bit select with an index past the width: `d[2]` and `d[3]` are `x`.
module index2(input clock, input reset, input [1:0] d, input [1:0] sel, output q);
  assign q = d[sel];
endmodule
