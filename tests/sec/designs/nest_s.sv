// The subject side of the pairs `nest_*`. The reference side is `nest_r.sv`. Each module has
// another text than its reference. A module with a name that ends in `_m` is a mutant. A module
// whose name ends in `_mp`, `_mq`, or `_mg` is correct, and it has the mutant of that level below
// it.

// The leaf: an accumulator with an enable.
module ng(input clock, input reset, input [3:0] d, input en, output [3:0] q);
  reg [3:0] s;
  always @(posedge clock) s <= reset ? 4'd0 : s + (en ? d : 4'd0);
  assign q = s;
endmodule

// The mutant leaf: it adds 1 where the enable is 0.
module ng_m(input clock, input reset, input [3:0] d, input en, output [3:0] q);
  reg [3:0] s;
  always @(posedge clock) s <= reset ? 4'd0 : s + (en ? d : 4'd1);
  assign q = s;
endmodule

module nq(input clock, input reset, input [3:0] x, input e, output [3:0] y);
  wire [3:0] q;
  reg [3:0] h;
  ng g(.clock(clock), .reset(reset), .d(x), .en(e), .q(q));
  always @(posedge clock) h <= reset ? 4'd0 : x ^ q;
  assign y = q + h;
endmodule

// The mutant first level: an OR in place of the XOR.
module nq_m(input clock, input reset, input [3:0] x, input e, output [3:0] y);
  wire [3:0] q;
  reg [3:0] h;
  ng g(.clock(clock), .reset(reset), .d(x), .en(e), .q(q));
  always @(posedge clock) h <= reset ? 4'd0 : x | q;
  assign y = q + h;
endmodule

module nq_mg(input clock, input reset, input [3:0] x, input e, output [3:0] y);
  wire [3:0] q;
  reg [3:0] h;
  ng_m g(.clock(clock), .reset(reset), .d(x), .en(e), .q(q));
  always @(posedge clock) h <= reset ? 4'd0 : x ^ q;
  assign y = q + h;
endmodule

module np(input clock, input reset, input [3:0] a, input b, output [3:0] z);
  wire [3:0] y;
  reg c;
  nq q(.clock(clock), .reset(reset), .x(a), .e(b && !c), .y(y));
  always @(posedge clock) c <= reset ? 1'b0 : c ^ 1'b1;
  assign z = c ? ~y : y;
endmodule

// The mutant second level: an OR in place of the AND of the enable.
module np_m(input clock, input reset, input [3:0] a, input b, output [3:0] z);
  wire [3:0] y;
  reg c;
  nq q(.clock(clock), .reset(reset), .x(a), .e(b || !c), .y(y));
  always @(posedge clock) c <= reset ? 1'b0 : c ^ 1'b1;
  assign z = c ? ~y : y;
endmodule

module np_mq(input clock, input reset, input [3:0] a, input b, output [3:0] z);
  wire [3:0] y;
  reg c;
  nq_m q(.clock(clock), .reset(reset), .x(a), .e(b && !c), .y(y));
  always @(posedge clock) c <= reset ? 1'b0 : c ^ 1'b1;
  assign z = c ? ~y : y;
endmodule

module np_mg(input clock, input reset, input [3:0] a, input b, output [3:0] z);
  wire [3:0] y;
  reg c;
  nq_mg q(.clock(clock), .reset(reset), .x(a), .e(b && !c), .y(y));
  always @(posedge clock) c <= reset ? 1'b0 : c ^ 1'b1;
  assign z = c ? ~y : y;
endmodule

module nt(input clock, input reset, input [3:0] a, input b, output [3:0] z, output w);
  wire [3:0] u;
  reg v;
  np p(.clock(clock), .reset(reset), .a(a), .b(b), .z(u));
  always @(posedge clock) v <= reset ? 1'b0 : u[0] ^ u[1] ^ u[2] ^ u[3];
  assign z = u;
  assign w = v;
endmodule

// The mutant third level: the inverse of the parity.
module nt_m(input clock, input reset, input [3:0] a, input b, output [3:0] z, output w);
  wire [3:0] u;
  reg v;
  np p(.clock(clock), .reset(reset), .a(a), .b(b), .z(u));
  always @(posedge clock) v <= reset ? 1'b0 : ~(u[0] ^ u[1] ^ u[2] ^ u[3]);
  assign z = u;
  assign w = v;
endmodule

module nt_mp(input clock, input reset, input [3:0] a, input b, output [3:0] z, output w);
  wire [3:0] u;
  reg v;
  np_m p(.clock(clock), .reset(reset), .a(a), .b(b), .z(u));
  always @(posedge clock) v <= reset ? 1'b0 : u[0] ^ u[1] ^ u[2] ^ u[3];
  assign z = u;
  assign w = v;
endmodule

module nt_mq(input clock, input reset, input [3:0] a, input b, output [3:0] z, output w);
  wire [3:0] u;
  reg v;
  np_mq p(.clock(clock), .reset(reset), .a(a), .b(b), .z(u));
  always @(posedge clock) v <= reset ? 1'b0 : u[0] ^ u[1] ^ u[2] ^ u[3];
  assign z = u;
  assign w = v;
endmodule

module nt_mg(input clock, input reset, input [3:0] a, input b, output [3:0] z, output w);
  wire [3:0] u;
  reg v;
  np_mg p(.clock(clock), .reset(reset), .a(a), .b(b), .z(u));
  always @(posedge clock) v <= reset ? 1'b0 : u[0] ^ u[1] ^ u[2] ^ u[3];
  assign z = u;
  assign w = v;
endmodule

module nd(input clock, input reset, input [3:0] a, input b, output [3:0] z);
  wire [3:0] y1, y2;
  nq q1(.clock(clock), .reset(reset), .x(a), .e(b), .y(y1));
  nq q2(.clock(clock), .reset(reset), .x(y1), .e(!b), .y(y2));
  assign z = y2;
endmodule

// The second instance has the mutant leaf.
module nd_mg(input clock, input reset, input [3:0] a, input b, output [3:0] z);
  wire [3:0] y1, y2;
  nq q1(.clock(clock), .reset(reset), .x(a), .e(b), .y(y1));
  nq_mg q2(.clock(clock), .reset(reset), .x(y1), .e(!b), .y(y2));
  assign z = y2;
endmodule

module nrq(input clock, input reset, input [3:0] x, input e, output [3:0] y);
  reg rq;
  always @(posedge clock) rq <= reset;
  ng g(.clock(clock), .reset(rq), .d(x), .en(e), .q(y));
endmodule

module nrm(input clock, input reset, input [3:0] a, input b, output [3:0] z);
  nrq q(.clock(clock), .reset(reset), .x(a), .e(b), .y(z));
endmodule

module nrp(input clock, input reset, input [3:0] a, input b, output [3:0] z);
  reg rq;
  always @(posedge clock) rq <= reset;
  nq q(.clock(clock), .reset(rq), .x(a), .e(b), .y(z));
endmodule

module nl(input clock, input reset, input i, output o);
  reg r;
  always @(posedge clock) r <= reset ? 1'b0 : i;
  assign o = i ^ r;
endmodule

module nlq(input clock, input reset, input x, output y);
  nl g(.clock(clock), .reset(reset), .i(x), .o(y));
endmodule

module nlp(input clock, input reset, input a, output z);
  wire w, y;
  nlq q(.clock(clock), .reset(reset), .x(w), .y(y));
  assign w = y ^ a;
  assign z = y;
endmodule

module nlm(input clock, input reset, input a, output z);
  nlq q(.clock(clock), .reset(reset), .x(a), .y(z));
endmodule

module nlt(input clock, input reset, input a, output z);
  wire w, y;
  nlm p(.clock(clock), .reset(reset), .a(w), .z(y));
  assign w = y ^ a;
  assign z = y;
endmodule

module nlx(input clock, input reset, input a, output z);
  wire y1, y2;
  nlq q1(.clock(clock), .reset(reset), .x(y2), .y(y1));
  nlq q2(.clock(clock), .reset(reset), .x(y1 ^ a), .y(y2));
  assign z = y2;
endmodule

// The leaf with the full border: `k` inverts the low bit of the next value.
module nk(input clock, input reset, input [3:0] d, input k, output [3:0] q);
  reg [3:0] r;
  always @(posedge clock) r <= reset ? 4'd0 : (d ^ r) ^ {3'd0, k};
  assign q = r;
endmodule

// The first level drives `k` with an input bit, not with the tie of the proof of the leaf.
module nkq(input clock, input reset, input [3:0] x, output [3:0] y);
  nk g(.clock(clock), .reset(reset), .d(x), .k(x[0]), .q(y));
endmodule

// The first level drives `k` with the tie of the proof of the leaf.
module nkq_ok(input clock, input reset, input [3:0] x, output [3:0] y);
  nk g(.clock(clock), .reset(reset), .d(x), .k(1'b0), .q(y));
endmodule

module nkp(input clock, input reset, input [3:0] a, output [3:0] z);
  nkq q(.clock(clock), .reset(reset), .x(a), .y(z));
endmodule

module nkp_ok(input clock, input reset, input [3:0] a, output [3:0] z);
  nkq_ok q(.clock(clock), .reset(reset), .x(a), .y(z));
endmodule

module ns(input clock, input reset, output o);
  reg [3:0] a;
  always @(posedge clock) if (reset) a <= 4'd0; else a <= a - 4'hf;
  assign o = a[3];
endmodule

module nsq(input clock, input reset, output y);
  ns g(.clock(clock), .reset(reset), .o(y));
endmodule

module nsp(input clock, input reset, output z);
  nsq q(.clock(clock), .reset(reset), .y(z));
endmodule
