// A child whose output reads its input with no register, and a parent that makes that input from the output.
module through(input [3:0] i, input [3:0] k, output [3:0] o);
  assign o = i & k;
endmodule
module loop(input clock, input reset, input [3:0] x, input [3:0] k, output [3:0] y);
  wire [3:0] o;
  through u (.i(o | x), .k(k), .o(o));
  assign y = o;
endmodule
