// The child of `outer.sv` on a clock that the parent gates with an input.
module stage(input clock, input [3:0] d, input en, output [3:0] q);
  reg [3:0] h;
  always @(posedge clock) h <= d;
  assign q = h;
endmodule
module outer(input clock, input reset, input [3:0] a, input go, output [3:0] y);
  stage u (.clock(clock & go), .d(a), .en(1'b1), .q(y));
endmodule
