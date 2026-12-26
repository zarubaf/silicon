// A register of 4,200 bits with no reset. The reference shows its high bit, and the subject shows 0.
module power_on_wide_high(input clock, input reset, output q);
  reg [4199:0] b;
  always @(posedge clock) b <= b;
  assign q = b[4199];
endmodule
module power_on_wide_zero(input clock, input reset, output q);
  reg [4199:0] b;
  always @(posedge clock) b <= b;
  assign q = 1'b0;
endmodule
