// `store` as a multiplexer.
module store_mux(input clock, input reset, input en, input [3:0] d, output [3:0] q);
  reg [3:0] st;
  always @(posedge clock) st <= en ? d : st;
  assign q = st;
endmodule
