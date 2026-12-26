// A child that passes its input, and its parent.
module cx(input [3:0] d, output [3:0] q);
  assign q = d;
endmodule
module top(input clock, input reset, input [3:0] d, output [3:0] o);
  cx u (.d(d), .q(o));
endmodule
