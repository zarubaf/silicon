// A register of 40 bits with the next value 0 and no reset. The first
// module shows its bit 39, and the second module gives 0. The two differ in
// cycle 0 when the power-on value of bit 39 is 1.
module top_bit_shown(input clock, output q);
  reg [39:0] r;
  always_ff @(posedge clock) r <= 40'd0;
  assign q = r[39];
endmodule

module top_bit_zero(input clock, output q);
  reg [39:0] r;
  always_ff @(posedge clock) r <= 40'd0;
  assign q = 1'b0;
endmodule
