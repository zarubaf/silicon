// `chain` with the reset as an AND mask before the register.
module chain_mask(input clock, input reset, output bad);
  reg [3:0] cnt;
  wire [3:0] next = cnt == 4'h3 ? 4'h0 : cnt + 4'h1;
  always @(posedge clock) cnt <= next & {4{~reset}};
  assign bad = ~reset & (cnt == 4'hf);
endmodule
