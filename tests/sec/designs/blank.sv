// A memory child that writes in each cycle, with `x` as its data when the enable is 0.
module blank(input clock, input we, input [1:0] wa, input [3:0] wd, input [1:0] ra, output [3:0] rd);
  reg [3:0] m [0:3];
  always @(posedge clock) m[wa] <= we ? wd : 4'bx;
  assign rd = m[ra];
endmodule
module show(input clock, input reset, input we, input [1:0] wa, input [3:0] wd, input [1:0] ra, output [3:0] q);
  blank mem (.clock(clock), .we(we), .wa(wa), .wd(wd), .ra(ra), .rd(q));
endmodule
