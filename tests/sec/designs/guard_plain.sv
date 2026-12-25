// The other child of the review: `o = d`, with the parent of `guard_late.sv`.
module guard(input clock, input reset, input [3:0] d, output [3:0] o);
  assign o = d;
endmodule
module late(input clock, input reset, input [3:0] a, output [3:0] y);
  reg rq;
  always @(posedge clock) rq <= reset;
  guard u (.clock(clock), .reset(rq), .d(a), .o(y));
endmodule
