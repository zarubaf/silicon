// `index_signed` with 0 for a negative index, by an unsigned select.
module index_signed_zero(input clock, input reset, input [3:0] e, input signed [2:0] i,
  output q);
  assign q = i[2] ? 1'b0 : e[i[1:0]];
endmodule
