// The sum of `sum_late.sv` with another register that no output reads.
module sum_late(input clock, input [3:0] a, input [3:0] b, output [3:0] y);
  reg [3:0] late;
  always @(posedge clock) late <= late + b;
  assign y = b + a;
endmodule
