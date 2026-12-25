// A memory that gives `x` when it does not read, as a memory module of `firtool`.
module maybe(input clock, input we, input [1:0] wa, input [3:0] wd, input re, input [1:0] ra, output [3:0] rd);
  reg [3:0] m [0:3];
  always @(posedge clock) if (we) m[wa] <= wd;
  assign rd = re ? m[ra] : 4'bx;
endmodule
module show(input clock, input reset, input we, input [1:0] wa, input [3:0] wd, input re, input [1:0] ra, output [3:0] q);
  maybe mem (.clock(clock), .we(we), .wa(wa), .wd(wd), .re(re), .ra(ra), .rd(q));
endmodule
