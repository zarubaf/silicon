// A sum as the output, and a register with no reset that no output reads.
module sum_late(input clock, input [3:0] a, input [3:0] b, output [3:0] y);
  reg [3:0] late;
  always @(posedge clock) late <= a;
  assign y = a + b;
endmodule
