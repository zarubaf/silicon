// Two registers with one next value and no reset. They differ only in their
// power-on values, so `q` can differ from 0 in cycle 0 only.
module twin(input clock, input reset, input [3:0] d, output [3:0] q);
  reg [3:0] a, b;
  always @(posedge clock) a <= d;
  always @(posedge clock) b <= d;
  assign q = a ^ b;
endmodule
