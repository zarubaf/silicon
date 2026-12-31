// The subject side of the pairs `free_*` and `lone_parent_free`: inputs of one side with a `free`
// line (the design of the Chipyard equivalence, section 4.16). The reference side is `lone_r.sv`.

// `ls` of `lone_s.sv`. `e1` reaches only the output `x1`, which the reference does not have.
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

// A mutant of `ls`: the output `q` reads the bit 1 of `e1`, which is 0 under a tie to 0.
module ls_output(
  input clock, input reset, input [3:0] d, input e0, input [1:0] e1,
  output [3:0] q, output stall, output [3:0] x0, output x1
);
  reg [3:0] r;
  reg w;
  always @(posedge clock) r <= reset ? 4'd0 : (r + d) ^ {3'd0, e0};
  always @(posedge clock) w <= reset ? 1'b0 : d[0];
  assign q = r ^ {3'd0, w ^ e1[1]};
  assign stall = e0;
  assign x0 = r;
  assign x1 = d[0] & e1[0];
endmodule

// A mutant of `ls`: the register `w` reads the bit 1 of `e1`.
module ls_shared(
  input clock, input reset, input [3:0] d, input e0, input [1:0] e1,
  output [3:0] q, output stall, output [3:0] x0, output x1
);
  reg [3:0] r;
  reg w;
  always @(posedge clock) r <= reset ? 4'd0 : (r + d) ^ {3'd0, e0};
  always @(posedge clock) w <= reset ? 1'b0 : d[0] ^ e1[1];
  assign q = r ^ {3'd0, w};
  assign stall = e0;
  assign x0 = r;
  assign x1 = d[0] & e1[0];
endmodule

// The parent `pa` of the reference with the full border of its child. It ties `e0` to 0, and it
// drives `e1` with the input `a`, which the proof `free_input` permits.
module pa(input clock, input reset, input [3:0] a, output [3:0] y);
  wire [3:0] q, x0;
  wire stall, x1;
  ls u (.clock(clock), .reset(reset), .d(a), .e0(1'b0), .e1(a[2:1]), .q(q), .stall(stall),
    .x0(x0), .x1(x1));
  assign y = stall ? 4'd0 : q;
endmodule
