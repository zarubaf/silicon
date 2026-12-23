// The pair of the review, first half: a register with no reset follows `d`.
module follow(input clock, input reset, input d, output q);
  reg r;
  always @(posedge clock) r <= d;
  assign q = r;
endmodule
