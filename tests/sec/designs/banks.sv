// A memory of 2**A words of W bits, with a registered read address and no read enable.
module store #(parameter A = 2, parameter W = 4) (input clock, input we, input [A-1:0] wa, input [W-1:0] wd, input [A-1:0] ra, output [W-1:0] rd);
  reg [W-1:0] m [0:(1<<A)-1];
  reg [A-1:0] ra_q;
  always @(posedge clock) if (we) m[wa] <= wd;
  always @(posedge clock) ra_q <= ra;
  assign rd = m[ra_q];
endmodule
// Two memory children: a write goes to both, and a read takes the word of the bank that the select gives.
module banks(input clock, input reset, input we, input [2:0] wa, input [5:0] wd, input [2:0] ra, input sel, output [5:0] q);
  wire [5:0] r0, r1;
  reg s_q;
  store #(.A(3), .W(6)) b0 (.clock(clock), .we(we), .wa(wa), .wd(wd), .ra(ra), .rd(r0));
  store #(.A(3), .W(6)) b1 (.clock(clock), .we(we), .wa(wa), .wd(~wd), .ra(ra), .rd(r1));
  always @(posedge clock) s_q <= sel;
  assign q = s_q ? ~r1 : r0;
endmodule
