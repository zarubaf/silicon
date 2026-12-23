// `index2` with 0 in place of each `x`. An engine that reads an `x` as 0
// proves the two equal, and an engine that reads it as free refutes them.
module index2_zero(input clock, input reset, input [1:0] d, input [1:0] sel, output q);
  assign q = sel[1] ? 1'b0 : d[sel[0]];
endmodule
