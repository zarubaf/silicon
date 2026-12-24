// `wide` with a mutant reset value: 1.
module wide_one(input clock, input reset, input [31:0] d, output [31:0] q);
  reg [31:0] r;
  always @(posedge clock) if (reset) r <= 1; else r <= d;
  assign q = r;
endmodule
