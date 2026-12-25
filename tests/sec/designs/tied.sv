// A child with two outputs that show one value, against itself.
module tie(input clock, input [3:0] i, output [3:0] a, output [3:0] b);
  reg [3:0] h;
  always @(posedge clock) h <= i;
  assign a = h;
  assign b = h;
endmodule
module tied(input clock, input reset, input [3:0] x, output [3:0] y, output [3:0] z);
  tie u (.clock(clock), .i(x), .a(y), .b(z));
endmodule
