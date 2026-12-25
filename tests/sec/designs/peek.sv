// A memory of 2**A words of W bits, with a registered read address and no read enable.
module store #(parameter A = 2, parameter W = 4) (input clock, input we, input [A-1:0] wa, input [W-1:0] wd, input [A-1:0] ra, output [W-1:0] rd);
  reg [W-1:0] m [0:(1<<A)-1];
  reg [A-1:0] ra_q;
  always @(posedge clock) if (we) m[wa] <= wd;
  always @(posedge clock) ra_q <= ra;
  assign rd = m[ra_q];
endmodule
// A parent that reads a word of a memory child with no write.
module peek(input clock, input reset, input [1:0] a, output [3:0] q);
  wire [3:0] rd;
  store mem (.clock(clock), .we(1'b0), .wa(2'd0), .wd(4'd0), .ra(a), .rd(rd));
  assign q = rd;
endmodule
