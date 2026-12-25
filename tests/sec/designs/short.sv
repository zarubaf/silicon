// A memory of three words with an address of two bits: the address 3 reads outside the range.
module short(input clock, input we, input [1:0] wa, input [3:0] wd, input [1:0] ra, output [3:0] rd);
  reg [3:0] m [0:2];
  always @(posedge clock) if (we) m[wa] <= wd;
  assign rd = m[ra];
endmodule
module show(input clock, input reset, input we, input [1:0] wa, input [3:0] wd, input [1:0] ra, output [3:0] q);
  short mem (.clock(clock), .we(we), .wa(wa), .wd(wd), .ra(ra), .rd(q));
endmodule
