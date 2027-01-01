// The review probes of the nested proofs: the reference side.
// A: a leaf register with no reset, two levels below the top.
module zg_nr(input clock, input reset, input [3:0] d, output [3:0] q);
  reg [3:0] r;
  always @(posedge clock) r <= r + d;
  assign q = r;
endmodule
module zc_nr(input clock, input reset, input [3:0] x, output [3:0] y);
  wire [3:0] q;
  zg_nr g(.clock(clock), .reset(reset), .d(x), .q(q));
  assign y = q ^ 4'h3;
endmodule
module zt_nr(input clock, input reset, input [3:0] a, output [3:0] z);
  wire [3:0] y;
  zc_nr c(.clock(clock), .reset(reset), .x(a), .y(y));
  assign z = y + 4'h1;
endmodule
// R and W: a leaf whose proof needs its reset (output compared after the reset only).
module zg_r(input clock, input reset, input [3:0] d, output [3:0] q);
  reg [3:0] r;
  always @(posedge clock) if (reset) r <= 4'd0; else r <= r + d;
  assign q = r;
endmodule
// R: the child gates the reset of the leaf with an input, on both sides.
module zc_r(input clock, input reset, input [3:0] x, input e, output [3:0] y);
  zg_r g(.clock(clock), .reset(reset & e), .d(x), .q(y));
endmodule
module zt_r(input clock, input reset, input [3:0] a, input b, output [3:0] z);
  zc_r c(.clock(clock), .reset(reset), .x(a), .e(b), .y(z));
endmodule
// W: the child passes the output of the leaf; the top reads it in cycle 0.
module zc_w(input clock, input reset, input [3:0] x, output [3:0] y);
  zg_r g(.clock(clock), .reset(reset), .d(x), .q(y));
endmodule
module zt_w(input clock, input reset, input [3:0] a, output [3:0] z);
  zc_w c(.clock(clock), .reset(reset), .x(a), .y(z));
endmodule
// B: ties at depth. The subject leaf has one more input `k`.
module zk(input clock, input reset, input [3:0] d, output [3:0] q);
  reg [3:0] r;
  always @(posedge clock) r <= reset ? 4'd0 : r ^ d;
  assign q = r;
endmodule
module zck(input clock, input reset, input [3:0] x, output [3:0] y);
  zk g(.clock(clock), .reset(reset), .d(x), .q(y));
endmodule
module ztk(input clock, input reset, input [3:0] a, output [3:0] z);
  zck c(.clock(clock), .reset(reset), .x(a), .y(z));
endmodule
// D0: a latch through an identity leaf two and three levels below the top.
module zid(input i, output o);
  assign o = i;
endmodule
module zcid(input i, output o);
  zid g(.i(i), .o(o));
endmodule
module zcid2(input i, output o);
  zcid c(.i(i), .o(o));
endmodule
module zd0(input clock, input reset, input x, output y);
  wire t, o;
  zcid c(.i(t), .o(o));
  assign t = o;
  assign y = o ^ x;
endmodule
module zd0b(input clock, input reset, input x, output y);
  wire t, o;
  zcid2 c(.i(t), .o(o));
  assign t = o;
  assign y = o ^ x;
endmodule
// D4: a false path in the reference leaf only (`i > 1'b1` is 0 for one bit), and a loop through the top.
module zfp(input clock, input reset, input i, output o);
  reg r;
  always @(posedge clock) r <= reset ? 1'b0 : i;
  assign o = r | (i > 1'b1);
endmodule
module zcfp(input clock, input reset, input i, output o);
  zfp g(.clock(clock), .reset(reset), .i(i), .o(o));
endmodule
module zd4(input clock, input reset, input x, output y);
  wire t, o;
  zcfp c(.clock(clock), .reset(reset), .i(t), .o(o));
  assign t = o ^ x;
  assign y = o;
endmodule
// D5/D6: a loop through a subject-only output of the leaf (dropped, or constant).
module zdo(input clock, input reset, input i, output o);
  reg r;
  always @(posedge clock) r <= reset ? 1'b0 : i;
  assign o = r;
endmodule
module zcdo(input clock, input reset, input i, output o);
  zdo g(.clock(clock), .reset(reset), .i(i), .o(o));
endmodule
module zd5(input clock, input reset, input x, output y);
  wire t, o;
  zcdo c(.clock(clock), .reset(reset), .i(t), .o(o));
  assign t = x;
  assign y = o;
endmodule
