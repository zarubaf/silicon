// A bit select with an index that stays inside the width.
module index4(input clock, input reset, input [3:0] d, input [1:0] sel, output q);
  assign q = d[sel];
endmodule
