// `chain` with the reset as an AND mask before the register. The reading of
// the reset does not see it: the register then counts as one with no reset.
module chain_mask(input clock, input reset, output bad);
  reg [3:0] cnt;
  wire [3:0] next = cnt == 4'h3 ? 4'h0 : cnt + 4'h1;
  always @(posedge clock) cnt <= next & {4{~reset}};
  assign bad = cnt == 4'hf;
endmodule
