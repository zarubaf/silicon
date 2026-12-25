// A memory child that writes under two nested conditions, against itself.
module store(input clock, input we, input en, input [1:0] wa, input [3:0] wd, input [1:0] ra, output [3:0] rd);
  reg [3:0] m [0:3];
  always @(posedge clock) if (we) if (en) m[wa] <= wd;
  assign rd = m[ra];
endmodule
module nested(input clock, input reset, input we, input en, input [1:0] wa, input [3:0] wd, input [1:0] ra, output [3:0] rd);
  store mem (.clock(clock), .we(we), .en(en), .wa(wa), .wd(wd), .ra(ra), .rd(rd));
endmodule
