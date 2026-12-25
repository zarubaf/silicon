// A register with the constant next value 0, and one with 1. Neither has a
// reset.
module fixed_zero(input clock, output q);
  reg r;
  always_ff @(posedge clock) r <= 1'b0;
  assign q = r;
endmodule

module fixed_one(input clock, output q);
  reg r;
  always_ff @(posedge clock) r <= 1'b1;
  assign q = r;
endmodule
