// `chain_mask` with a mutant mask: the reset clears only the bits 0 to 2,
// so bit 3 can be 1 after a reset.
module chain_mask_part(input clock, input reset, output bad);
  reg [3:0] cnt;
  wire [3:0] next = cnt == 4'h3 ? 4'h0 : cnt + 4'h1;
  always @(posedge clock) cnt <= next & {1'b1, {3{~reset}}};
  assign bad = ~reset & (cnt == 4'hf);
endmodule
