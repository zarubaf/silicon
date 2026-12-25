// Storage with no reset that no output reads: `q` is 0 in each cycle.
module store_zero(input clock, input reset, input en, input [3:0] d, output [3:0] q);
  reg [3:0] c;
  always @(posedge clock) if (en) c <= d;
  assign q = 4'h0;
endmodule
