// `reset_low` with a mutant reset value: 1.
module reset_low_one(input clock, input reset_n, input d, output q);
  reg r;
  always @(posedge clock)
    if (!reset_n) r <= 1'b1;
    else r <= d;
  assign q = r;
endmodule
