// `divide` with a register after the division.
module divide_reg(input clock, input reset, input [3:0] x, input [3:0] y, output [3:0] q);
  reg [3:0] r;
  always @(posedge clock) r <= reset ? 4'h0 : x / y;
  assign q = r;
endmodule
