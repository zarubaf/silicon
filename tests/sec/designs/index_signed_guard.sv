// `index_signed` with a guard for a negative index.
module index_signed_guard(input clock, input reset, input [3:0] e, input signed [2:0] i,
  output q);
  assign q = i < 0 ? 1'b0 : e[i];
endmodule
