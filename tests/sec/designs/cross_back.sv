// `cross.sv` with the path the other way: the output of `c2` drives the input of `c1`. The outputs are the same.
module through(input [3:0] i, input [3:0] k, output [3:0] o);
  assign o = i & k;
endmodule
module crossing(input clock, input reset, input [3:0] x, input [3:0] k, output [3:0] y1, output [3:0] y2);
  wire [3:0] o1, o2;
  through c1 (.i(o2), .k(k), .o(o1));
  through c2 (.i(x), .k(k), .o(o2));
  assign y1 = o1;
  assign y2 = o2;
endmodule
