// The reference side of the pairs `proof_*` and `proven_*`: parents with children that have their
// own proofs (the design of the Chipyard equivalence, section 4.15). The subject side is
// `proof_s.sv`. Each child has another text there, and each parent has the same text there.

// An accumulator with a register enable.
module acc(input clock, input reset, input [3:0] d, input en, output [3:0] q);
  reg [3:0] r;
  always @(posedge clock) if (reset) r <= 4'd0; else if (en) r <= r + d;
  assign q = r;
endmodule

// A register of its input, shown one bit to the left.
module dbl(input clock, input reset, input [3:0] a, output [3:0] y);
  reg [3:0] t;
  always @(posedge clock) t <= reset ? 4'd0 : a;
  assign y = t << 1;
endmodule

// A difference with no clock and no reset.
module sub(input [3:0] a, input [3:0] b, output [3:0] o);
  assign o = a - b;
endmodule

// An output that reads its input and is always 0.
module zero(input i, output o);
  assign o = i > 1'b1;
endmodule

// An output that shows 15 in cycle 0 where its register with no reset starts at 0.
module early(input clock, input reset, input [3:0] d, output [3:0] o);
  reg z;
  always @(posedge clock) z <= 1'b1;
  assign o = z ? d : 4'hf;
endmodule

// The child of the review: it gives `~d` until its reset sets `ok`.
module guard(input clock, input reset, input [3:0] d, output [3:0] o);
  reg ok;
  always @(posedge clock) ok <= reset ? 1'b1 : ok;
  assign o = (ok | reset) ? d : ~d;
endmodule

// A register with a second register that no output reads.
module keep(input clock, input reset, input [3:0] d, output [3:0] q);
  reg [3:0] r;
  reg [3:0] junk;
  always @(posedge clock) r <= reset ? 4'd0 : d;
  always @(posedge clock) junk <= d ^ r;
  assign q = r;
endmodule

// A counter with no partner that inverts the output when it reaches 3.
module count(input clock, input reset, input [3:0] d, output [3:0] o);
  reg [1:0] c;
  always @(posedge clock) c <= reset ? 2'd0 : c + 2'd1;
  assign o = (c == 2'd3 && !reset) ? ~d : d;
endmodule

// An accumulator on the first clock and a register on the second clock.
module acc2(input clock, input clock_b, input reset, input [3:0] d, output [3:0] q, output [3:0] h);
  reg [3:0] r;
  reg [3:0] g;
  always @(posedge clock) r <= reset ? 4'd0 : r + d;
  always @(posedge clock_b) g <= d;
  assign q = r;
  assign h = g;
endmodule

// A memory of four words with a registered read address and no read enable.
module store(input clock, input we, input [1:0] wa, input [3:0] wd, input [1:0] ra, output [3:0] rd);
  reg [3:0] m [0:3];
  reg [1:0] ra_q;
  always @(posedge clock) if (we) m[wa] <= wd;
  always @(posedge clock) ra_q <= ra;
  assign rd = m[ra_q];
endmodule

// One child.
module p_one(input clock, input reset, input [3:0] x, input e, output [3:0] y);
  wire [3:0] q;
  acc u (.clock(clock), .reset(reset), .d(x), .en(e), .q(q));
  assign y = q ^ 4'h5;
endmodule

// Two children in sequence, with logic before, between, and after them.
module p_seq(input clock, input reset, input [3:0] x, input e, output [3:0] y);
  wire [3:0] q;
  wire [3:0] w;
  acc a (.clock(clock), .reset(reset), .d(x ^ 4'h3), .en(e), .q(q));
  dbl b (.clock(clock), .reset(reset), .a(q + 4'h1), .y(w));
  assign y = w | {3'b000, e};
endmodule

// A child in a loop through a register of the parent.
module p_loop(input clock, input reset, input [3:0] x, output [3:0] y);
  reg [3:0] f;
  wire [3:0] q;
  acc u (.clock(clock), .reset(reset), .d(f ^ x), .en(1'b1), .q(q));
  always @(posedge clock) f <= reset ? 4'd0 : q + 4'd1;
  assign y = q;
endmodule

// A child on the first clock, and a register of the parent on the second clock.
module p_two(input clock, input clock_b, input reset, input [3:0] x, output [3:0] y, output [3:0] z);
  wire [3:0] q;
  reg [3:0] g;
  acc u (.clock(clock), .reset(reset), .d(x), .en(1'b1), .q(q));
  always @(posedge clock_b) g <= q;
  assign y = q;
  assign z = g;
endmodule

// A child on the second clock.
module p_other(input clock, input clock_b, input reset, input [3:0] x, output [3:0] y);
  acc u (.clock(clock_b), .reset(reset), .d(x), .en(1'b1), .q(y));
endmodule

// A child whose ports have other names in the subject.
module p_sub(input clock, input reset, input [3:0] x, input [3:0] z, output [3:0] y);
  sub u (.a(x), .b(z), .o(y));
endmodule

// A loop through a child that reads its input in this text only.
module p_zero(input clock, input reset, input x, output y);
  wire t;
  wire o;
  zero u (.i(t), .o(o));
  assign t = o ^ x;
  assign y = t;
endmodule

// A child whose output differs in the reset, and a child that reads it.
module p_early(input clock, input reset, input [3:0] x, output [3:0] y);
  wire [3:0] o;
  early a (.clock(clock), .reset(reset), .d(x), .o(o));
  dbl b (.clock(clock), .reset(reset), .a(o), .y(y));
endmodule

// The same child, and an output that hides it in the reset.
module p_early_gated(input clock, input reset, input [3:0] x, output [3:0] y);
  wire [3:0] o;
  early a (.clock(clock), .reset(reset), .d(x), .o(o));
  assign y = reset ? 4'd0 : o;
endmodule

// The parent of the review: it delays the reset of the child by one register.
module p_late(input clock, input reset, input [3:0] x, output [3:0] y);
  reg rq;
  always @(posedge clock) rq <= reset;
  guard u (.clock(clock), .reset(rq), .d(x), .o(y));
endmodule

// A parent that never resets its child.
module p_never(input clock, input reset, input [3:0] x, output [3:0] y);
  guard u (.clock(clock), .reset(1'b0), .d(x), .o(y));
endmodule

// A child with a register that no output reads.
module p_keep(input clock, input reset, input [3:0] x, output [3:0] y);
  keep u (.clock(clock), .reset(reset), .d(x), .q(y));
endmodule

// A child whose proof fails after three cycles.
module p_count(input clock, input reset, input [3:0] x, output [3:0] y);
  count u (.clock(clock), .reset(reset), .d(x), .o(y));
endmodule

// A child with a proof in steps, and both its clocks on the one clock of the parent.
module p_mode(input clock, input reset, input [3:0] x, output [3:0] y, output [3:0] z);
  acc2 u (.clock(clock), .clock_b(clock), .reset(reset), .d(x), .q(y), .h(z));
endmodule

// The parent of the memory review: the read address is 0 where the parent does not read.
module p_fetch(input clock, input reset, input ren, input [1:0] a, input we, input [1:0] wa, input [3:0] wd, output [3:0] rdata);
  store mem (.clock(clock), .we(we), .wa(wa), .wd(wd), .ra(ren ? a : 2'd0), .rd(rdata));
endmodule

// A parent of a parent with a child proof.
module g_one(input clock, input reset, input [3:0] x, input e, output [3:0] y);
  p_one p (.clock(clock), .reset(reset), .x(x), .e(e), .y(y));
endmodule

// A counter whose output shows only its high bit: smtbmc gives no proof at its depth.
module slow(input clock, input reset, output o);
  reg [3:0] a;
  always @(posedge clock) a <= reset ? 4'd0 : a + 4'd1;
  assign o = a[3];
endmodule

// A wrapper of `inc` with its output inverted in one bit.
module wrap(input clock, input reset, input [3:0] d, output [3:0] q);
  wire [3:0] t;
  inc i (.d(d), .o(t));
  assign q = t ^ 4'h1;
endmodule

// A child with a pin of the direction `inout`.
module pad(input clock, input reset, input [3:0] d, inout [3:0] io, output [3:0] q);
  assign q = d;
endmodule

module p_pad(input clock, input reset, input [3:0] x, output [3:0] y);
  wire [3:0] w;
  pad u (.clock(clock), .reset(reset), .d(x), .io(w), .q(y));
endmodule

module p_slow(input clock, input reset, output y);
  slow u (.clock(clock), .reset(reset), .o(y));
endmodule

// A child of one text inside a child with a proof.
module inc(input [3:0] d, output [3:0] o);
  assign o = d + 4'd1;
endmodule

module p_wrap(input clock, input reset, input [3:0] x, output [3:0] y);
  wrap u (.clock(clock), .reset(reset), .d(x), .q(y));
endmodule
