// The behavior of `chain` after a reset, with no state.
module zero(input clock, input reset, output bad);
  assign bad = 1'b0;
endmodule
