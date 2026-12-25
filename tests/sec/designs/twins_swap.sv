// `twins.sv` with the names of the two instances swapped.
module stage(input clock, input [3:0] d, input en, output [3:0] q);
  reg [3:0] h;
  always @(posedge clock) if (en) h <= d;
  assign q = h;
endmodule
module twins(input clock, input reset, input [3:0] a, input go, output [3:0] y1, output [3:0] y2);
  stage u2 (.clock(clock), .d(a), .en(go), .q(y1));
  stage u1 (.clock(clock), .d(~a), .en(go), .q(y2));
endmodule
