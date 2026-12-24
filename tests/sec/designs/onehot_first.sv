// `onehot` with the first select first, as a simulator reads it.
module onehot_first(input clock, input reset, input [1:0] s, input [1:0] d, output q);
  assign q = s[0] ? d[0] : s[1] ? d[1] : 1'b0;
endmodule
