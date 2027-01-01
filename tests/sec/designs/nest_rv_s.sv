// The review probes of the nested proofs: the subject side.
module zg_nr(input clock, input reset, input [3:0] d, output [3:0] q);
  reg [3:0] s;
  always @(posedge clock) s <= d + s;
  assign q = s;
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
module zg_r(input clock, input reset, input [3:0] d, output [3:0] q);
  reg [3:0] s;
  always @(posedge clock) s <= reset ? 4'd0 : s + d;
  assign q = s;
endmodule
module zc_r(input clock, input reset, input [3:0] x, input e, output [3:0] y);
  zg_r g(.clock(clock), .reset(reset & e), .d(x), .q(y));
endmodule
module zt_r(input clock, input reset, input [3:0] a, input b, output [3:0] z);
  zc_r c(.clock(clock), .reset(reset), .x(a), .e(b), .y(z));
endmodule
module zc_w(input clock, input reset, input [3:0] x, output [3:0] y);
  zg_r g(.clock(clock), .reset(reset), .d(x), .q(y));
endmodule
module zt_w(input clock, input reset, input [3:0] a, output [3:0] z);
  zc_w c(.clock(clock), .reset(reset), .x(a), .y(z));
endmodule
// `k` inverts the low bit of the next value; the proof of the leaf ties it to 0.
module zk(input clock, input reset, input [3:0] d, input k, output [3:0] q);
  reg [3:0] r;
  always @(posedge clock) r <= reset ? 4'd0 : (d ^ r) ^ {3'd0, k};
  assign q = r;
endmodule
// The child passes its own subject-only input `k` to the tied pin of the leaf.
module zck(input clock, input reset, input [3:0] x, input k, output [3:0] y);
  zk g(.clock(clock), .reset(reset), .d(x), .k(k), .q(y));
endmodule
module ztk(input clock, input reset, input [3:0] a, output [3:0] z);
  zck c(.clock(clock), .reset(reset), .x(a), .k(1'b0), .y(z));
endmodule
// The top drives the child tie with the wrong constant.
module ztk_bad(input clock, input reset, input [3:0] a, output [3:0] z);
  zck c(.clock(clock), .reset(reset), .x(a), .k(1'b1), .y(z));
endmodule
// The top drives the child tie with an input bit.
module ztk_in(input clock, input reset, input [3:0] a, output [3:0] z);
  zck c(.clock(clock), .reset(reset), .x(a), .k(a[0]), .y(z));
endmodule
module zid(input i, output o);
  assign o = i & 1'b1;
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
module zfp(input clock, input reset, input i, output o);
  reg r;
  always @(posedge clock) r <= reset ? 1'b0 : i;
  assign o = r;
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
// The subject leaf has the outputs `d` (a path from `i`) and `k` (0, with a false path from `i`).
module zdo(input clock, input reset, input i, output o, output d, output k);
  reg r;
  always @(posedge clock) r <= reset ? 1'b0 : i;
  assign o = r;
  assign d = i;
  assign k = i > 1'b1;
endmodule
module zcdo(input clock, input reset, input i, output o, output cd, output ck);
  zdo g(.clock(clock), .reset(reset), .i(i), .o(o), .d(cd), .k(ck));
endmodule
// D5: the loop closes through the dropped output.
module zd5(input clock, input reset, input x, output y);
  wire t, o, cd, ck;
  zcdo c(.clock(clock), .reset(reset), .i(t), .o(o), .cd(cd), .ck(ck));
  assign t = x | (cd > 1'b1);
  assign y = o;
endmodule
// D6: the loop closes through the constant output.
module zd6(input clock, input reset, input x, output y);
  wire t, o, cd, ck;
  zcdo c(.clock(clock), .reset(reset), .i(t), .o(o), .cd(cd), .ck(ck));
  assign t = x ^ ck;
  assign y = o;
endmodule
