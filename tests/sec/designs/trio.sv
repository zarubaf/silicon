// A memory of three words. A read of the address 3 gives 0, and a write to it sets no word.
module trio(input clock, input reset, input [1:0] ra, input [1:0] wa, input [3:0] d, input we, output [3:0] q);
  reg [3:0] slot [0:2];
  always @(posedge clock) if (we) slot[wa] <= d;
  assign q = ra == 2'd3 ? 4'd0 : slot[ra];
endmodule
