// `bank.sv` with a start value of each word: each read before a write gives 0.
module bank(input clock, input reset, input [1:0] ra, input [1:0] wa, input [3:0] d, input we, output [3:0] q);
  reg [3:0] slot [0:3];
  integer i;
  initial for (i = 0; i < 4; i = i + 1) slot[i] = 4'h0;
  always @(posedge clock) if (we) slot[wa] <= d;
  assign q = slot[ra];
endmodule
