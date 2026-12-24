// A register with a reset that acts on 0.
module reset_low(input clock, input reset_n, input d, output q);
  reg r;
  always @(posedge clock)
    if (!reset_n) r <= 1'b0;
    else r <= d;
  assign q = r;
endmodule
