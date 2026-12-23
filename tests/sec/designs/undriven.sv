// A wire with no driver.
module undriven(input clock, input reset, input d, output q);
  wire w;
  assign q = d & w;
endmodule
