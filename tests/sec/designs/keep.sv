// A register that keeps its power-on value.
module keep(input clock, output q);
  reg a;
  always @(posedge clock) a <= a;
  assign q = a;
endmodule
