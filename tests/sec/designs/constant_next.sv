// A register with the next value 0 and no reset: it shows its power-on value
// in cycle 0 only.
module constant_next(input clock, input reset, input [3:0] d, output [3:0] q);
  reg [3:0] r;
  always @(posedge clock) r <= 4'h0;
  assign q = r;
endmodule
