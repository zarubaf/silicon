// A module with a register on each of two clocks.
module two_clocks(input clock, input clock_b, input reset, input d, output q);
  reg a;
  reg b;
  always @(posedge clock) a <= reset ? 1'b0 : d;
  always @(posedge clock_b) b <= a;
  assign q = b;
endmodule
