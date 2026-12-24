// `bank.sv` with no write to the address 3: the word 3 keeps its power-on value.
module bank(input clock, input reset, input [1:0] ra, input [1:0] wa, input [3:0] d, input we, output [3:0] q);
  reg [3:0] slot [0:3];
  always @(posedge clock) if (we && wa != 2'd3) slot[wa] <= d;
  assign q = slot[ra];
endmodule
