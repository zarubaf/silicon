// A bit select with a signed index: the values -4 to -1 are outside `e`.
module index_signed(input clock, input reset, input [3:0] e, input signed [2:0] i, output q);
  assign q = e[i];
endmodule
