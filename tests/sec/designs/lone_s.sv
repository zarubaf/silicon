// The subject side of the pairs `lone_*` and `proven_lone*` (the design of the Chipyard
// equivalence, section 4.16). The reference side is `lone_r.sv`. The subject child has the full
// border of a library module: two inputs that the parent ties to 0, and three outputs that the
// reference child does not have.

// `lr` of the reference with the full border. `e0` changes the accumulator, and `stall` shows it.
// `x0` shows the accumulator, and `x1` reads `e1`.
module ls(
  input clock, input reset, input [3:0] d, input e0, input [1:0] e1,
  output [3:0] q, output stall, output [3:0] x0, output x1
);
  reg [3:0] r;
  reg w;
  always @(posedge clock) r <= reset ? 4'd0 : (r + d) ^ {3'd0, e0};
  always @(posedge clock) w <= reset ? 1'b0 : d[0];
  assign q = r ^ {3'd0, w};
  assign stall = e0;
  assign x0 = r;
  assign x1 = d[0] & e1[0];
endmodule

// A mutant of `ls`: `w` takes the bit 1 of the input.
module lsm(
  input clock, input reset, input [3:0] d, input e0, input [1:0] e1,
  output [3:0] q, output stall, output [3:0] x0, output x1
);
  reg [3:0] r;
  reg w;
  always @(posedge clock) r <= reset ? 4'd0 : (r + d) ^ {3'd0, e0};
  always @(posedge clock) w <= reset ? 1'b0 : d[1];
  assign q = r ^ {3'd0, w};
  assign stall = e0;
  assign x0 = r;
  assign x1 = d[0] & e1[0];
endmodule

// The parent `pa` of the reference with the full border of its child: it ties `e0` and `e1` to
// 0, and it reads `stall`.
module pa(input clock, input reset, input [3:0] a, output [3:0] y);
  wire [3:0] q, x0;
  wire stall, x1;
  ls u (.clock(clock), .reset(reset), .d(a), .e0(1'b0), .e1(2'd0), .q(q), .stall(stall), .x0(x0),
    .x1(x1));
  assign y = stall ? 4'd0 : q;
endmodule

// A mutant of `pa`: the output inverts its low bit.
module pa_mutant(input clock, input reset, input [3:0] a, output [3:0] y);
  wire [3:0] q, x0;
  wire stall, x1;
  ls u (.clock(clock), .reset(reset), .d(a), .e0(1'b0), .e1(2'd0), .q(q), .stall(stall), .x0(x0),
    .x1(x1));
  assign y = (stall ? 4'd0 : q) ^ 4'd1;
endmodule

// `pa` with the mutant child `lsm`.
module pa_child(input clock, input reset, input [3:0] a, output [3:0] y);
  wire [3:0] q, x0;
  wire stall, x1;
  lsm u (.clock(clock), .reset(reset), .d(a), .e0(1'b0), .e1(2'd0), .q(q), .stall(stall), .x0(x0),
    .x1(x1));
  assign y = stall ? 4'd0 : q;
endmodule

// `pa` that drives `e0` with 1.
module pa_one(input clock, input reset, input [3:0] a, output [3:0] y);
  wire [3:0] q, x0;
  wire stall, x1;
  ls u (.clock(clock), .reset(reset), .d(a), .e0(1'b1), .e1(2'd0), .q(q), .stall(stall), .x0(x0),
    .x1(x1));
  assign y = stall ? 4'd0 : q;
endmodule

// `pa` that drives `e0` with a register. The reset clears it, and it keeps its value after that.
module pa_reg(input clock, input reset, input [3:0] a, output [3:0] y);
  wire [3:0] q, x0;
  wire stall, x1;
  reg z;
  always @(posedge clock) z <= reset ? 1'b0 : z;
  ls u (.clock(clock), .reset(reset), .d(a), .e0(z), .e1(2'd0), .q(q), .stall(stall), .x0(x0),
    .x1(x1));
  assign y = stall ? 4'd0 : q;
endmodule

// `pa` that drives `e0` with the reset, which is 0 after the reset.
module pa_reset(input clock, input reset, input [3:0] a, output [3:0] y);
  wire [3:0] q, x0;
  wire stall, x1;
  ls u (.clock(clock), .reset(reset), .d(a), .e0(reset), .e1(2'd0), .q(q), .stall(stall),
    .x0(x0), .x1(x1));
  assign y = stall ? 4'd0 : q;
endmodule

// `pa` that ties `e0` to 0 on one path of a multiplexer only.
module pa_mux(input clock, input reset, input [3:0] a, output [3:0] y);
  wire [3:0] q, x0;
  wire stall, x1;
  ls u (.clock(clock), .reset(reset), .d(a), .e0(a[3] ? 1'b0 : a[2]), .e1(2'd0), .q(q),
    .stall(stall), .x0(x0), .x1(x1));
  assign y = stall ? 4'd0 : q;
endmodule

// `pa` whose output reads `x0`, an output of one side with no claim.
module pa_out(input clock, input reset, input [3:0] a, output [3:0] y);
  wire [3:0] q, x0;
  wire stall, x1;
  ls u (.clock(clock), .reset(reset), .d(a), .e0(1'b0), .e1(2'd0), .q(q), .stall(stall), .x0(x0),
    .x1(x1));
  assign y = (stall ? 4'd0 : q) ^ x0;
endmodule

// The parent `ph` of the reference, whose register `h` also reads `x0`.
module ph(input clock, input reset, input [3:0] a, output [3:0] y);
  wire [3:0] q, x0;
  wire stall, x1;
  reg [3:0] h;
  ls u (.clock(clock), .reset(reset), .d(a), .e0(1'b0), .e1(2'd0), .q(q), .stall(stall), .x0(x0),
    .x1(x1));
  always @(posedge clock) h <= (stall ? 4'd0 : q) ^ x0;
  assign y = h;
endmodule

// `pa` with a register of `x0` that nothing reads.
module pa_dead(input clock, input reset, input [3:0] a, output [3:0] y);
  wire [3:0] q, x0;
  wire stall, x1;
  reg [3:0] z;
  ls u (.clock(clock), .reset(reset), .d(a), .e0(1'b0), .e1(2'd0), .q(q), .stall(stall), .x0(x0),
    .x1(x1));
  always @(posedge clock) z <= x0;
  assign y = stall ? 4'd0 : q;
endmodule

// `pa` whose output is correct only where `stall` is 1.
module pa_need(input clock, input reset, input [3:0] a, output [3:0] y);
  wire [3:0] q, x0;
  wire stall, x1;
  ls u (.clock(clock), .reset(reset), .d(a), .e0(1'b0), .e1(2'd0), .q(q), .stall(stall), .x0(x0),
    .x1(x1));
  assign y = stall ? q : 4'd0;
endmodule

// `pa` that gives `x1` back to the input of the child, a path through the child and the parent.
module pa_cycle(input clock, input reset, input [3:0] a, output [3:0] y);
  wire [3:0] q, x0;
  wire stall, x1;
  ls u (.clock(clock), .reset(reset), .d(a ^ {3'd0, x1}), .e0(1'b0), .e1(2'd0), .q(q),
    .stall(stall), .x0(x0), .x1(x1));
  assign y = stall ? 4'd0 : q;
endmodule

// The parent `pt` of the reference with two children `ls`, each with its inputs `e1` at 0.
module pt(input clock, input reset, input [3:0] a, input [3:0] b, output [3:0] y);
  wire [3:0] p, q, x0, z0;
  wire stall_u, stall_v, x1, z1;
  ls u (.clock(clock), .reset(reset), .d(a), .e0(1'b0), .e1(2'd0), .q(p), .stall(stall_u),
    .x0(x0), .x1(x1));
  ls v (.clock(clock), .reset(reset), .d(b), .e0(1'b0), .e1(2'd0), .q(q), .stall(stall_v),
    .x0(z0), .x1(z1));
  assign y = p ^ q;
endmodule

// The parents `pc_net` and `pc_gate` of the reference with the full border of their child. The
// clock `clock_b` and the input `g` have no reader here.
module pc_net(input clock, input clock_b, input reset, input [3:0] a, output [3:0] y);
  wire [3:0] q, x0;
  wire stall, x1;
  ls u (.clock(clock), .reset(reset), .d(a), .e0(1'b0), .e1(2'd0), .q(q), .stall(stall), .x0(x0),
    .x1(x1));
  assign y = stall ? 4'd0 : q;
endmodule

module pc_gate(input clock, input g, input reset, input [3:0] a, output [3:0] y);
  wire [3:0] q, x0;
  wire stall, x1;
  ls u (.clock(clock), .reset(reset), .d(a), .e0(1'b0), .e1(2'd0), .q(q), .stall(stall), .x0(x0),
    .x1(x1));
  assign y = stall ? 4'd0 : q;
endmodule
