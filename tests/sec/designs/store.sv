// Storage with no reset.
module store(input clock, input reset, input en, input [3:0] d, output [3:0] q);
  reg [3:0] st;
  always @(posedge clock) if (en) st <= d;
  assign q = st;
endmodule
