// A register with a reset that acts on 0. The reading of the reset does not
// see it: the register then counts as one with no reset.
module reset_low(input clock, input reset_n, input d, output q);
  reg r;
  always @(posedge clock)
    if (!reset_n) r <= 1'b0;
    else r <= d;
  assign q = r;
endmodule
