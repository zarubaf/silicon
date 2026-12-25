// `keep.sv` with a start value of the register: it shows 0 in each cycle.
module keep(input clock, output q);
  reg a = 1'b0;
  always @(posedge clock) a <= a;
  assign q = a;
endmodule
