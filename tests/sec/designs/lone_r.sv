// The reference side of the pairs `lone_*` and `proven_lone*`: children and parents with ports
// of one side (the design of the Chipyard equivalence, section 4.16). The subject side is
// `lone_s.sv`. The reference child has the reduced border that a generator gives where the parent
// ties inputs and reads few outputs.

// An accumulator and a register of the low input bit.
module lr(input clock, input reset, input [3:0] d, output [3:0] q);
  reg [3:0] r;
  reg w;
  always @(posedge clock) r <= reset ? 4'd0 : r + d;
  always @(posedge clock) w <= reset ? 1'b0 : d[0];
  assign q = r ^ {3'd0, w};
endmodule

// `lr` with the register `w` on a second clock pin, which the parent drives with its clock.
module lrc(input clock, input clock_u, input reset, input [3:0] d, output [3:0] q);
  reg [3:0] r;
  reg w;
  always @(posedge clock) r <= reset ? 4'd0 : r + d;
  always @(posedge clock_u) w <= reset ? 1'b0 : d[0];
  assign q = r ^ {3'd0, w};
endmodule

// One child `lr`.
module pa(input clock, input reset, input [3:0] a, output [3:0] y);
  wire [3:0] q;
  lr u (.clock(clock), .reset(reset), .d(a), .q(q));
  assign y = q;
endmodule

// `pa` with a register `h` of the output of the child.
module ph(input clock, input reset, input [3:0] a, output [3:0] y);
  wire [3:0] q;
  reg [3:0] h;
  lr u (.clock(clock), .reset(reset), .d(a), .q(q));
  always @(posedge clock) h <= q;
  assign y = h;
endmodule

// Two children `lr`.
module pt(input clock, input reset, input [3:0] a, input [3:0] b, output [3:0] y);
  wire [3:0] p, q;
  lr u (.clock(clock), .reset(reset), .d(a), .q(p));
  lr v (.clock(clock), .reset(reset), .d(b), .q(q));
  assign y = p ^ q;
endmodule

// One child `lrc` with its two clock pins on the clock.
module pc(input clock, input reset, input [3:0] a, output [3:0] y);
  wire [3:0] q;
  lrc u (.clock(clock), .clock_u(clock), .reset(reset), .d(a), .q(q));
  assign y = q;
endmodule

// `pc` with the second clock pin on a second clock of the parent.
module pc_net(input clock, input clock_b, input reset, input [3:0] a, output [3:0] y);
  wire [3:0] q;
  lrc u (.clock(clock), .clock_u(clock_b), .reset(reset), .d(a), .q(q));
  assign y = q;
endmodule

// `pc` with the second clock pin on the clock through a gate.
module pc_gate(input clock, input g, input reset, input [3:0] a, output [3:0] y);
  wire [3:0] q;
  lrc u (.clock(clock), .clock_u(clock & g), .reset(reset), .d(a), .q(q));
  assign y = q;
endmodule
