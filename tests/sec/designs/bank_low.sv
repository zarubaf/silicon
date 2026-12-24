// `bank.sv` with a write enable that acts on 0.
module bank(input clock, input reset, input [1:0] ra, input [1:0] wa, input [3:0] d, input we, output [3:0] q);
  reg [3:0] slot [0:3];
  always @(posedge clock) if (!we) slot[wa] <= d;
  assign q = slot[ra];
endmodule
