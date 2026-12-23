// The behavior of `index4` as multiplexers.
module index4_mux(input clock, input reset, input [3:0] d, input [1:0] sel, output q);
  assign q = sel[1] ? (sel[0] ? d[3] : d[2]) : (sel[0] ? d[1] : d[0]);
endmodule
