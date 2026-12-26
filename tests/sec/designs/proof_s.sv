// The subject side of the pairs `proof_*` and `proven_*`, against `proof_r.sv`. Each child has
// another text here, and each parent has the same text, except the mutants at the end.

// The accumulator, with the enable in the next value.
module acc(input clock, input reset, input [3:0] d, input en, output [3:0] q);
  reg [3:0] s;
  wire [3:0] sum = s + (en ? d : 4'd0);
  always @(posedge clock) s <= reset ? 4'd0 : sum;
  assign q = s;
endmodule

// A mutant of the accumulator: its reset value is 1.
module acc_bad(input clock, input reset, input [3:0] d, input en, output [3:0] q);
  reg [3:0] s;
  wire [3:0] sum = s + (en ? d : 4'd0);
  always @(posedge clock) s <= reset ? 4'd1 : sum;
  assign q = s;
endmodule

// The register of its input, with the shift as a concatenation.
module dbl(input clock, input reset, input [3:0] a, output [3:0] y);
  reg [3:0] t2;
  always @(posedge clock) if (reset) t2 <= 4'd0; else t2 <= a;
  assign y = {t2[2:0], 1'b0};
endmodule

// The difference with other names of the ports, in the other order.
module sub(input [3:0] p, input [3:0] q, output [3:0] o);
  assign o = q - p;
endmodule

// The output 0, with no path from the input.
module zero(input i, output o);
  assign o = 1'b0;
endmodule

// The output with no value of its own in cycle 0.
module early(input clock, input reset, input [3:0] d, output [3:0] o);
  assign o = d;
endmodule

// The other child of the review: `o = d`.
module guard(input clock, input reset, input [3:0] d, output [3:0] o);
  assign o = d;
endmodule

// The register with no second register.
module keep(input clock, input reset, input [3:0] d, output [3:0] q);
  reg [3:0] s;
  always @(posedge clock) s <= reset ? 4'd0 : d;
  assign q = s;
endmodule

// The output with no counter.
module count(input clock, input reset, input [3:0] d, output [3:0] o);
  assign o = d;
endmodule

// The accumulator on the first clock with its sum as a wire, and the register on the second clock.
module acc2(input clock, input clock_b, input reset, input [3:0] d, output [3:0] q, output [3:0] h);
  reg [3:0] r2;
  reg [3:0] g2;
  wire [3:0] n = r2 + d;
  always @(posedge clock) if (reset) r2 <= 4'd0; else r2 <= n;
  always @(posedge clock_b) g2 <= d;
  assign q = r2;
  assign h = g2;
endmodule

// The memory as four registers.
module store(input clock, input we, input [1:0] wa, input [3:0] wd, input [1:0] ra, output [3:0] rd);
  reg [3:0] w0;
  reg [3:0] w1;
  reg [3:0] w2;
  reg [3:0] w3;
  reg [1:0] ra_q;
  always @(posedge clock) if (we && wa == 2'd0) w0 <= wd;
  always @(posedge clock) if (we && wa == 2'd1) w1 <= wd;
  always @(posedge clock) if (we && wa == 2'd2) w2 <= wd;
  always @(posedge clock) if (we && wa == 2'd3) w3 <= wd;
  always @(posedge clock) ra_q <= ra;
  assign rd = ra_q == 2'd0 ? w0 : ra_q == 2'd1 ? w1 : ra_q == 2'd2 ? w2 : w3;
endmodule

module p_one(input clock, input reset, input [3:0] x, input e, output [3:0] y);
  wire [3:0] q;
  acc u (.clock(clock), .reset(reset), .d(x), .en(e), .q(q));
  assign y = q ^ 4'h5;
endmodule

module p_seq(input clock, input reset, input [3:0] x, input e, output [3:0] y);
  wire [3:0] q;
  wire [3:0] w;
  acc a (.clock(clock), .reset(reset), .d(x ^ 4'h3), .en(e), .q(q));
  dbl b (.clock(clock), .reset(reset), .a(q + 4'h1), .y(w));
  assign y = w | {3'b000, e};
endmodule

module p_loop(input clock, input reset, input [3:0] x, output [3:0] y);
  reg [3:0] f;
  wire [3:0] q;
  acc u (.clock(clock), .reset(reset), .d(f ^ x), .en(1'b1), .q(q));
  always @(posedge clock) f <= reset ? 4'd0 : q + 4'd1;
  assign y = q;
endmodule

module p_two(input clock, input clock_b, input reset, input [3:0] x, output [3:0] y, output [3:0] z);
  wire [3:0] q;
  reg [3:0] g;
  acc u (.clock(clock), .reset(reset), .d(x), .en(1'b1), .q(q));
  always @(posedge clock_b) g <= q;
  assign y = q;
  assign z = g;
endmodule

module p_other(input clock, input clock_b, input reset, input [3:0] x, output [3:0] y);
  acc u (.clock(clock_b), .reset(reset), .d(x), .en(1'b1), .q(y));
endmodule

// The ports of the child by their names here: `q` is `a` of the reference, and `p` is `b`.
module p_sub(input clock, input reset, input [3:0] x, input [3:0] z, output [3:0] y);
  sub u (.q(x), .p(z), .o(y));
endmodule

module p_zero(input clock, input reset, input x, output y);
  wire t;
  wire o;
  zero u (.i(t), .o(o));
  assign t = o ^ x;
  assign y = t;
endmodule

module p_early(input clock, input reset, input [3:0] x, output [3:0] y);
  wire [3:0] o;
  early a (.clock(clock), .reset(reset), .d(x), .o(o));
  dbl b (.clock(clock), .reset(reset), .a(o), .y(y));
endmodule

module p_early_gated(input clock, input reset, input [3:0] x, output [3:0] y);
  wire [3:0] o;
  early a (.clock(clock), .reset(reset), .d(x), .o(o));
  assign y = reset ? 4'd0 : o;
endmodule

module p_late(input clock, input reset, input [3:0] x, output [3:0] y);
  reg rq;
  always @(posedge clock) rq <= reset;
  guard u (.clock(clock), .reset(rq), .d(x), .o(y));
endmodule

module p_never(input clock, input reset, input [3:0] x, output [3:0] y);
  guard u (.clock(clock), .reset(1'b0), .d(x), .o(y));
endmodule

module p_keep(input clock, input reset, input [3:0] x, output [3:0] y);
  keep u (.clock(clock), .reset(reset), .d(x), .q(y));
endmodule

module p_count(input clock, input reset, input [3:0] x, output [3:0] y);
  count u (.clock(clock), .reset(reset), .d(x), .o(y));
endmodule

module p_mode(input clock, input reset, input [3:0] x, output [3:0] y, output [3:0] z);
  acc2 u (.clock(clock), .clock_b(clock), .reset(reset), .d(x), .q(y), .h(z));
endmodule

// The parent of the memory review: the read address is 1 where the parent does not read.
module p_fetch(input clock, input reset, input ren, input [1:0] a, input we, input [1:0] wa, input [3:0] wd, output [3:0] rdata);
  store mem (.clock(clock), .we(we), .wa(wa), .wd(wd), .ra(ren ? a : 2'd1), .rd(rdata));
endmodule

module g_one(input clock, input reset, input [3:0] x, input e, output [3:0] y);
  p_one p (.clock(clock), .reset(reset), .x(x), .e(e), .y(y));
endmodule

// The mutants of the parents. Each changes one value.
module p_one_mutant(input clock, input reset, input [3:0] x, input e, output [3:0] y);
  wire [3:0] q;
  acc u (.clock(clock), .reset(reset), .d(x), .en(e), .q(q));
  assign y = q ^ 4'h4;
endmodule

module p_seq_before(input clock, input reset, input [3:0] x, input e, output [3:0] y);
  wire [3:0] q;
  wire [3:0] w;
  acc a (.clock(clock), .reset(reset), .d(x ^ 4'h2), .en(e), .q(q));
  dbl b (.clock(clock), .reset(reset), .a(q + 4'h1), .y(w));
  assign y = w | {3'b000, e};
endmodule

module p_seq_between(input clock, input reset, input [3:0] x, input e, output [3:0] y);
  wire [3:0] q;
  wire [3:0] w;
  acc a (.clock(clock), .reset(reset), .d(x ^ 4'h3), .en(e), .q(q));
  dbl b (.clock(clock), .reset(reset), .a(q + 4'h2), .y(w));
  assign y = w | {3'b000, e};
endmodule

module p_seq_after(input clock, input reset, input [3:0] x, input e, output [3:0] y);
  wire [3:0] q;
  wire [3:0] w;
  acc a (.clock(clock), .reset(reset), .d(x ^ 4'h3), .en(e), .q(q));
  dbl b (.clock(clock), .reset(reset), .a(q + 4'h1), .y(w));
  assign y = w | {e, 3'b000};
endmodule

module p_loop_mutant(input clock, input reset, input [3:0] x, output [3:0] y);
  reg [3:0] f;
  wire [3:0] q;
  acc u (.clock(clock), .reset(reset), .d(f ^ x), .en(1'b1), .q(q));
  always @(posedge clock) f <= reset ? 4'd0 : q + 4'd2;
  assign y = q;
endmodule

module p_two_mutant(input clock, input clock_b, input reset, input [3:0] x, output [3:0] y, output [3:0] z);
  wire [3:0] q;
  reg [3:0] g;
  acc u (.clock(clock), .reset(reset), .d(x), .en(1'b1), .q(q));
  always @(posedge clock_b) g <= q + 4'd1;
  assign y = q;
  assign z = g;
endmodule

// The ports of the child in the other order: `p` gets `x`.
module p_sub_swap(input clock, input reset, input [3:0] x, input [3:0] z, output [3:0] y);
  sub u (.p(x), .q(z), .o(y));
endmodule

module p_mode_mutant(input clock, input reset, input [3:0] x, output [3:0] y, output [3:0] z);
  acc2 u (.clock(clock), .clock_b(clock), .reset(reset), .d(x ^ 4'h1), .q(y), .h(z));
endmodule

// The parents with the mutant of the accumulator as their child.
module p_one_child(input clock, input reset, input [3:0] x, input e, output [3:0] y);
  wire [3:0] q;
  acc_bad u (.clock(clock), .reset(reset), .d(x), .en(e), .q(q));
  assign y = q ^ 4'h5;
endmodule

module p_seq_child(input clock, input reset, input [3:0] x, input e, output [3:0] y);
  wire [3:0] q;
  wire [3:0] w;
  acc_bad a (.clock(clock), .reset(reset), .d(x ^ 4'h3), .en(e), .q(q));
  dbl b (.clock(clock), .reset(reset), .a(q + 4'h1), .y(w));
  assign y = w | {3'b000, e};
endmodule

module p_loop_child(input clock, input reset, input [3:0] x, output [3:0] y);
  reg [3:0] f;
  wire [3:0] q;
  acc_bad u (.clock(clock), .reset(reset), .d(f ^ x), .en(1'b1), .q(q));
  always @(posedge clock) f <= reset ? 4'd0 : q + 4'd1;
  assign y = q;
endmodule

module p_two_child(input clock, input clock_b, input reset, input [3:0] x, output [3:0] y, output [3:0] z);
  wire [3:0] q;
  reg [3:0] g;
  acc_bad u (.clock(clock), .reset(reset), .d(x), .en(1'b1), .q(q));
  always @(posedge clock_b) g <= q;
  assign y = q;
  assign z = g;
endmodule

// The counter with its next value as a wire.
module slow(input clock, input reset, output o);
  reg [3:0] b;
  wire [3:0] n = b + 4'd1;
  always @(posedge clock) if (reset) b <= 4'd0; else b <= n;
  assign o = b[3];
endmodule

// The wrapper with the bit as a concatenation.
module wrap(input clock, input reset, input [3:0] d, output [3:0] q);
  wire [3:0] t;
  inc i (.d(d), .o(t));
  assign q = {t[3:1], ~t[0]};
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
