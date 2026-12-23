// The pair of the review, second half: a register with no reset follows `~d`.
module invert(input clock, input reset, input d, output q);
  reg r;
  always @(posedge clock) r <= ~d;
  assign q = r;
endmodule
