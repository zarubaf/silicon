// A register of 32 bits with a reset to 0. Yosys writes the 32-bit constant
// in decimal.
module wide(input clock, input reset, input [31:0] d, output [31:0] q);
  reg [31:0] r;
  always @(posedge clock) if (reset) r <= 0; else r <= d;
  assign q = r;
endmodule
