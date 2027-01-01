// The reference side of the pairs `nest_*`: proofs whose maps name the proofs of their own
// children (the design of the Chipyard equivalence, section 4.15). The subject side is
// `nest_s.sv`. Each module has another text there. The levels are `nt` over `np` over `nq` over
// the leaf `ng`, with the instances `p`, `q`, and `g`.

// The leaf: an accumulator with an enable.
module ng(input clock, input reset, input [3:0] d, input en, output [3:0] q);
  reg [3:0] r;
  always @(posedge clock) if (reset) r <= 4'd0; else if (en) r <= r + d;
  assign q = r;
endmodule

// The leaf in a module with a register of its own.
module nq(input clock, input reset, input [3:0] x, input e, output [3:0] y);
  wire [3:0] q;
  reg [3:0] h;
  ng g(.clock(clock), .reset(reset), .d(x), .en(e), .q(q));
  always @(posedge clock) h <= reset ? 4'd0 : q ^ x;
  assign y = h + q;
endmodule

// The second level, with a toggle that gates the enable.
module np(input clock, input reset, input [3:0] a, input b, output [3:0] z);
  wire [3:0] y;
  reg c;
  nq q(.clock(clock), .reset(reset), .x(a), .e(b & ~c), .y(y));
  always @(posedge clock) c <= reset ? 1'b0 : ~c;
  assign z = y ^ {4{c}};
endmodule

// The third level, with the parity of the second level in a register.
module nt(input clock, input reset, input [3:0] a, input b, output [3:0] z, output w);
  wire [3:0] u;
  reg v;
  np p(.clock(clock), .reset(reset), .a(a), .b(b), .z(u));
  always @(posedge clock) v <= reset ? 1'b0 : ^u;
  assign z = u;
  assign w = v;
endmodule

// Two instances of the first level: one proof for two parents and two instances.
module nd(input clock, input reset, input [3:0] a, input b, output [3:0] z);
  wire [3:0] y1, y2;
  nq q1(.clock(clock), .reset(reset), .x(a), .e(b), .y(y1));
  nq q2(.clock(clock), .reset(reset), .x(y1), .e(~b), .y(y2));
  assign z = y2;
endmodule

// The first level with the reset of the leaf one cycle late.
module nrq(input clock, input reset, input [3:0] x, input e, output [3:0] y);
  reg rq;
  always @(posedge clock) rq <= reset;
  ng g(.clock(clock), .reset(rq), .d(x), .en(e), .q(y));
endmodule

// The first level with the late reset of the leaf, below a second level.
module nrm(input clock, input reset, input [3:0] a, input b, output [3:0] z);
  nrq q(.clock(clock), .reset(reset), .x(a), .e(b), .y(z));
endmodule

// The second level with the reset of the first level one cycle late.
module nrp(input clock, input reset, input [3:0] a, input b, output [3:0] z);
  reg rq;
  always @(posedge clock) rq <= reset;
  nq q(.clock(clock), .reset(rq), .x(a), .e(b), .y(z));
endmodule

// A leaf with a combinational path from its input to its output.
module nl(input clock, input reset, input i, output o);
  reg r;
  always @(posedge clock) r <= reset ? 1'b0 : i;
  assign o = r ^ i;
endmodule

// The path of the leaf is the only path from `x` to `y`.
module nlq(input clock, input reset, input x, output y);
  nl g(.clock(clock), .reset(reset), .i(x), .o(y));
endmodule

// A loop through the parent that closes only through the leaf below `q`.
module nlp(input clock, input reset, input a, output z);
  wire w, y;
  nlq q(.clock(clock), .reset(reset), .x(w), .y(y));
  assign w = y ^ a;
  assign z = y;
endmodule

// The first level below a second level, with no loop.
module nlm(input clock, input reset, input a, output z);
  nlq q(.clock(clock), .reset(reset), .x(a), .y(z));
endmodule

// A loop through the parent that closes only through the leaf two levels below `p`.
module nlt(input clock, input reset, input a, output z);
  wire w, y;
  nlm p(.clock(clock), .reset(reset), .a(w), .z(y));
  assign w = y ^ a;
  assign z = y;
endmodule

// A loop across two instances of the first level, each with its path through its leaf.
module nlx(input clock, input reset, input a, output z);
  wire y1, y2;
  nlq q1(.clock(clock), .reset(reset), .x(y2), .y(y1));
  nlq q2(.clock(clock), .reset(reset), .x(y1 ^ a), .y(y2));
  assign z = y2;
endmodule

// A leaf with a reduced border: the subject leaf has one more input, which its proof ties to 0.
module nk(input clock, input reset, input [3:0] d, output [3:0] q);
  reg [3:0] r;
  always @(posedge clock) r <= reset ? 4'd0 : r ^ d;
  assign q = r;
endmodule

// The leaf with the reduced border below a first level, and that level below a second level.
module nkq(input clock, input reset, input [3:0] x, output [3:0] y);
  nk g(.clock(clock), .reset(reset), .d(x), .q(y));
endmodule

module nkp(input clock, input reset, input [3:0] a, output [3:0] z);
  nkq q(.clock(clock), .reset(reset), .x(a), .y(z));
endmodule

// A counter whose output shows only its high bit: `smtbmc` gives no proof at its depth.
module ns(input clock, input reset, output o);
  reg [3:0] a;
  always @(posedge clock) a <= reset ? 4'd0 : a + 4'd1;
  assign o = a[3];
endmodule

module nsq(input clock, input reset, output y);
  ns g(.clock(clock), .reset(reset), .o(y));
endmodule

module nsp(input clock, input reset, output z);
  nsq q(.clock(clock), .reset(reset), .y(z));
endmodule
