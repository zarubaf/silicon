// Designs with an asynchronous reset for the pairs `async_*`. Each one is
// written for this repository.

// `r` loads `d` where `en` is 1, and the reset clears it at once.
module async_load(input clock, input reset, input en, input [1:0] d, output [1:0] q);
  reg [1:0] r;
  always @(posedge clock, posedge reset)
    if (reset) r <= 2'd0;
    else if (en) r <= d;
  assign q = r;
endmodule

// A mutant: `r` loads the inverse of `d`.
module async_load_mutant(input clock, input reset, input en, input [1:0] d, output [1:0] q);
  reg [1:0] r;
  always @(posedge clock, posedge reset)
    if (reset) r <= 2'd0;
    else if (en) r <= ~d;
  assign q = r;
endmodule

// `async_load` with another register name.
module async_renamed(input clock, input reset, input en, input [1:0] d, output [1:0] q);
  reg [1:0] x;
  always @(posedge clock, posedge reset)
    if (reset) x <= 2'd0;
    else if (en) x <= d;
  assign q = x;
endmodule

// A mutant of `async_renamed`: `x` loads `d` also where `en` is 0.
module async_renamed_mutant(input clock, input reset, input en, input [1:0] d, output [1:0] q);
  reg [1:0] x;
  always @(posedge clock, posedge reset)
    if (reset) x <= 2'd0;
    else x <= d;
  assign q = x;
endmodule

// `r` has a synchronous reset, and the output is 0 where the reset is 1. In
// each cycle with one reset value, it equals `async_load`. After a reset
// pulse between two edges, `async_load` shows 0, and this design does not.
module sync_masked(input clock, input reset, input en, input [1:0] d, output [1:0] q);
  reg [1:0] r;
  always @(posedge clock)
    if (reset) r <= 2'd0;
    else if (en) r <= d;
  assign q = reset ? 2'd0 : r;
endmodule

// `r` has a synchronous reset.
module sync_load(input clock, input reset, input en, input [1:0] d, output [1:0] q);
  reg [1:0] r;
  always @(posedge clock)
    if (reset) r <= 2'd0;
    else if (en) r <= d;
  assign q = r;
endmodule

// The reset value is 1.
module async_one(input clock, input reset, input en, input [1:0] d, output [1:0] q);
  reg [1:0] r;
  always @(posedge clock, posedge reset)
    if (reset) r <= 2'd1;
    else if (en) r <= d;
  assign q = r;
endmodule

// The reset acts on 0.
module async_low(input clock, input reset, input en, input [1:0] d, output [1:0] q);
  reg [1:0] r;
  always @(posedge clock, negedge reset)
    if (!reset) r <= 2'd0;
    else if (en) r <= d;
  assign q = r;
endmodule

// The register clears with a copy of the reset of one cycle before.
module async_late(input clock, input reset, input en, input [1:0] d, output [1:0] q);
  reg [1:0] r;
  reg late;
  always @(posedge clock) late <= reset;
  always @(posedge clock, posedge late)
    if (late) r <= 2'd0;
    else if (en) r <= d;
  assign q = r;
endmodule

// The reset value has an `x`.
module async_unknown(input clock, input reset, input en, input [1:0] d, output [1:0] q);
  reg [1:0] r;
  always @(posedge clock, posedge reset)
    if (reset) r <= 2'bx0;
    else if (en) r <= d;
  assign q = r;
endmodule

// The reset loads `d`, which is not a constant.
module async_load_value(input clock, input reset, input en, input [1:0] d, output [1:0] q);
  reg [1:0] r;
  always @(posedge clock, posedge reset)
    if (reset) r <= d;
    else if (en) r <= ~r;
  assign q = r;
endmodule

// `en` sets the register at once, and the reset clears it at once.
module async_set_reset(input clock, input reset, input en, input [1:0] d, output [1:0] q);
  reg [1:0] r;
  always @(posedge clock, posedge reset, posedge en)
    if (reset) r <= 2'd0;
    else if (en) r <= 2'd3;
    else r <= d;
  assign q = r;
endmodule

// The output reads the clock.
module async_clock_data(input clock, input reset, input en, input [1:0] d, output [1:0] q);
  reg [1:0] r;
  always @(posedge clock, posedge reset)
    if (reset) r <= 2'd0;
    else if (en) r <= d;
  assign q = r & {2{~clock}};
endmodule

// The register keeps its value, and the reset clears it at once. Thus it
// shows 0 from step 0 on.
module hold_async(input clock, input reset, input clear, output [1:0] q);
  reg [1:0] r;
  always @(posedge clock, posedge reset)
    if (reset) r <= 2'd0;
    else r <= r;
  assign q = r;
endmodule

// The register keeps its value, and it has no reset. Thus it shows its
// power-on value.
module hold_none(input clock, input reset, input clear, output [1:0] q);
  reg [1:0] r;
  always @(posedge clock) r <= r;
  assign q = r;
endmodule

// The register keeps its value, and `clear` clears it at once. Thus it shows
// its power-on value until `clear` is 1.
module hold_input(input clock, input reset, input clear, output [1:0] q);
  reg [1:0] r;
  always @(posedge clock, posedge clear)
    if (clear) r <= 2'd0;
    else r <= r;
  assign q = r;
endmodule

// A reset synchronizer: the reset sets both registers at once, and they
// clear one after the other.
module async_synchronizer(input clock, input reset, output q);
  reg s0, s1;
  always @(posedge clock, posedge reset)
    if (reset) begin
      s0 <= 1'b1;
      s1 <= 1'b1;
    end else begin
      s0 <= 1'b0;
      s1 <= s0;
    end
  assign q = s1;
endmodule

// A mutant: the second register clears at the first edge.
module async_synchronizer_mutant(input clock, input reset, output q);
  reg s0, s1;
  always @(posedge clock, posedge reset)
    if (reset) begin
      s0 <= 1'b1;
      s1 <= 1'b1;
    end else begin
      s0 <= 1'b0;
      s1 <= 1'b0;
    end
  assign q = s1;
endmodule

// Two clocks: `a` on `clock` has a synchronous reset, and `b` on `clock_b`
// copies `a` and has an asynchronous reset.
module async_clocks(input clock, input clock_b, input reset, input [1:0] d,
                    output [1:0] q, output [1:0] p);
  reg [1:0] a;
  reg [1:0] b;
  always @(posedge clock) a <= reset ? 2'd0 : d;
  always @(posedge clock_b, posedge reset)
    if (reset) b <= 2'd0;
    else b <= a;
  assign q = a;
  assign p = b;
endmodule

// A mutant: `b` copies the inverse of `a`.
module async_clocks_mutant(input clock, input clock_b, input reset, input [1:0] d,
                           output [1:0] q, output [1:0] p);
  reg [1:0] a;
  reg [1:0] b;
  always @(posedge clock) a <= reset ? 2'd0 : d;
  always @(posedge clock_b, posedge reset)
    if (reset) b <= 2'd0;
    else b <= ~a;
  assign q = a;
  assign p = b;
endmodule

// `b` has a synchronous reset on `clock_b`.
module async_clocks_sync(input clock, input clock_b, input reset, input [1:0] d,
                         output [1:0] q, output [1:0] p);
  reg [1:0] a;
  reg [1:0] b;
  always @(posedge clock) a <= reset ? 2'd0 : d;
  always @(posedge clock_b) b <= reset ? 2'd0 : a;
  assign q = a;
  assign p = b;
endmodule

// A child that holds its input, with an asynchronous reset.
module async_stage(input clock, input reset, input [1:0] d, output [1:0] q);
  reg [1:0] h;
  always @(posedge clock, posedge reset)
    if (reset) h <= 2'd0;
    else h <= d;
  assign q = h;
endmodule

// A parent of `async_stage`.
module async_parent(input clock, input reset, input en, input [1:0] d, output [1:0] q);
  async_stage u (.clock(clock), .reset(reset), .d(en ? d : 2'd1), .q(q));
endmodule

// A mutant of `async_parent`: the child gets 2 in place of 1.
module async_parent_mutant(input clock, input reset, input en, input [1:0] d,
                           output [1:0] q);
  async_stage u (.clock(clock), .reset(reset), .d(en ? d : 2'd2), .q(q));
endmodule

// The child gets its reset only where `en` is 1.
module async_parent_enable(input clock, input reset, input en, input [1:0] d,
                           output [1:0] q);
  async_stage u (.clock(clock), .reset(reset & en), .d(en ? d : 2'd1), .q(q));
endmodule

// The reset of the child is its own output, so a path goes from the reset
// pin of the child to its output and back.
module async_parent_cycle(input clock, input reset, input en, input [1:0] d,
                          output [1:0] q);
  wire [1:0] h;
  async_stage u (.clock(clock), .reset(reset | h[0]), .d(d), .q(h));
  assign q = h;
endmodule

// A child that holds a flag, with a synchronous reset.
module async_flag(input clock, input reset, input set, output q);
  reg f;
  always @(posedge clock) f <= reset ? 1'b0 : set;
  assign q = f;
endmodule

// The output of the child `u` clears `r` at once.
module async_from_child(input clock, input reset, input en, input [1:0] d, output [1:0] q);
  wire clear;
  reg [1:0] r;
  async_flag u (.clock(clock), .reset(reset), .set(en), .q(clear));
  always @(posedge clock, posedge clear)
    if (clear) r <= 2'd0;
    else r <= d;
  assign q = r;
endmodule

// A mutant: the output of the child clears `r` only where `d[0]` is 1.
module async_from_child_mutant(input clock, input reset, input en, input [1:0] d,
                               output [1:0] q);
  wire clear;
  wire gate = clear & d[0];
  reg [1:0] r;
  async_flag u (.clock(clock), .reset(reset), .set(en), .q(clear));
  always @(posedge clock, posedge gate)
    if (gate) r <= 2'd0;
    else r <= d;
  assign q = r;
endmodule
