// `bank.sv` with words of three bits.
module bank(input clock, input reset, input [1:0] ra, input [1:0] wa, input [3:0] d, input we, output [3:0] q);
  reg [2:0] slot [0:3];
  always @(posedge clock) if (we) slot[wa] <= d[2:0];
  assign q = {1'b0, slot[ra]};
endmodule
