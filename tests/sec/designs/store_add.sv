// Storage with no reset behind logic: `st` loads `d + 1`.
module store_add(input clock, input reset, input en, input [3:0] d, output [3:0] q);
  reg [3:0] st;
  always @(posedge clock) st <= en ? d + 4'd1 : st;
  assign q = st;
endmodule
