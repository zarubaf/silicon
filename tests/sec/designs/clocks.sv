// Designs with two clocks for the pairs `clocks_*`. The register `a` is on
// `clock` and has a reset. The register `b` is on `clock_b` and copies `a`.
module clocks_two(input clock, input clock_b, input reset, input en, input [1:0] d,
                  output [1:0] q, output [1:0] p);
  reg [1:0] a;
  reg [1:0] b;
  always @(posedge clock) a <= reset ? 2'd0 : d;
  always @(posedge clock_b) b <= a;
  assign q = a;
  assign p = b;
endmodule

// The same design with other register names and another name of the second clock.
module clocks_renamed(input clock, input clk2, input reset, input en, input [1:0] d,
                      output [1:0] q, output [1:0] p);
  reg [1:0] x;
  reg [1:0] y;
  always @(posedge clock) x <= reset ? 2'd0 : d;
  always @(posedge clk2) y <= x;
  assign q = x;
  assign p = y;
endmodule

// A mutant of `clocks_renamed`: the copy adds 1.
module clocks_renamed_mutant(input clock, input clk2, input reset, input en, input [1:0] d,
                             output [1:0] q, output [1:0] p);
  reg [1:0] x;
  reg [1:0] y;
  always @(posedge clock) x <= reset ? 2'd0 : d;
  always @(posedge clk2) y <= x + 2'd1;
  assign q = x;
  assign p = y;
endmodule

// A mutant: the copy inverts `a`.
module clocks_mutant(input clock, input clock_b, input reset, input en, input [1:0] d,
                     output [1:0] q, output [1:0] p);
  reg [1:0] a;
  reg [1:0] b;
  always @(posedge clock) a <= reset ? 2'd0 : d;
  always @(posedge clock_b) b <= ~a;
  assign q = a;
  assign p = b;
endmodule

// Each register is on the other clock.
module clocks_swap(input clock, input clock_b, input reset, input en, input [1:0] d,
                   output [1:0] q, output [1:0] p);
  reg [1:0] a;
  reg [1:0] b;
  always @(posedge clock_b) a <= reset ? 2'd0 : d;
  always @(posedge clock) b <= a;
  assign q = a;
  assign p = b;
endmodule

// `b` is on `clock`, so it equals `clocks_two` only when the two clocks rise together.
module clocks_moved(input clock, input clock_b, input reset, input en, input [1:0] d,
                    output [1:0] q, output [1:0] p);
  reg [1:0] a;
  reg [1:0] b;
  always @(posedge clock) a <= reset ? 2'd0 : d;
  always @(posedge clock) b <= a;
  assign q = a;
  assign p = b;
endmodule

// `b` reads the reset, so it equals `clocks_two` only when `clock_b` does not rise while the reset is 1.
module clocks_reset_b(input clock, input clock_b, input reset, input en, input [1:0] d,
                      output [1:0] q, output [1:0] p);
  reg [1:0] a;
  reg [1:0] b;
  always @(posedge clock) a <= reset ? 2'd0 : d;
  always @(posedge clock_b) b <= reset ? 2'd0 : a;
  assign q = a;
  assign p = b;
endmodule

// `b` is on the falling edge of `clock_b`.
module clocks_fall(input clock, input clock_b, input reset, input en, input [1:0] d,
                   output [1:0] q, output [1:0] p);
  reg [1:0] a;
  reg [1:0] b;
  always @(posedge clock) a <= reset ? 2'd0 : d;
  always @(negedge clock_b) b <= a;
  assign q = a;
  assign p = b;
endmodule

// `b` reads its own clock as data. A simulator reads 1 at the edge, so `b` gets the inverse of `a`.
module clocks_data(input clock, input clock_b, input reset, input en, input [1:0] d,
                   output [1:0] q, output [1:0] p);
  reg [1:0] a;
  reg [1:0] b;
  always @(posedge clock) a <= reset ? 2'd0 : d;
  always @(posedge clock_b) b <= clock_b ? ~a : a;
  assign q = a;
  assign p = b;
endmodule

// `b` copies `a` only where `en` is 1, with a register enable.
module clocks_enable(input clock, input clock_b, input reset, input en, input [1:0] d,
                     output [1:0] q, output [1:0] p);
  reg [1:0] a;
  reg [1:0] b;
  always @(posedge clock) a <= reset ? 2'd0 : d;
  always @(posedge clock_b) if (en) b <= a;
  assign q = a;
  assign p = b;
endmodule

// `b` copies `a` on a clock that `en` gates.
module clocks_gated(input clock, input clock_b, input reset, input en, input [1:0] d,
                    output [1:0] q, output [1:0] p);
  reg [1:0] a;
  reg [1:0] b;
  wire gated = clock_b & en;
  always @(posedge clock) a <= reset ? 2'd0 : d;
  always @(posedge gated) b <= a;
  assign q = a;
  assign p = b;
endmodule

// A child that holds its input.
module clocks_stage(input clock, input [1:0] d, output [1:0] q);
  reg [1:0] h;
  always @(posedge clock) h <= d;
  assign q = h;
endmodule

// A parent with its child on `clock_b`.
module clocks_parent(input clock, input clock_b, input reset, input en, input [1:0] d,
                     output [1:0] q, output [1:0] p);
  reg [1:0] a;
  always @(posedge clock) a <= reset ? 2'd0 : d;
  clocks_stage u (.clock(clock_b), .d(a), .q(p));
  assign q = a;
endmodule

// The same parent with its child on `clock`.
module clocks_parent_a(input clock, input clock_b, input reset, input en, input [1:0] d,
                       output [1:0] q, output [1:0] p);
  reg [1:0] a;
  always @(posedge clock) a <= reset ? 2'd0 : d;
  clocks_stage u (.clock(clock), .d(a), .q(p));
  assign q = a;
endmodule

// `ar` keeps the value of its reset, and `qb` shows it on `clock_b`, cleared by the reset.
module clocks_first_hold(input clock, input clock_b, input reset, output q);
  reg ar;
  reg qb;
  always @(posedge clock) ar <= reset ? 1'b0 : ar;
  always @(posedge clock_b) qb <= reset ? 1'b0 : ar;
  assign q = qb;
endmodule

// `qb` is always 0. This equals `clocks_first_hold` only when `ar` has its reset value before the reset falls.
module clocks_first_zero(input clock, input clock_b, input reset, output q);
  reg ar;
  reg qb;
  always @(posedge clock) ar <= reset ? 1'b0 : ar;
  always @(posedge clock_b) qb <= 1'b0;
  assign q = qb;
endmodule

// A cell between the second clock and an output.
module clocks_output(input clock, input clock_b, input reset, input en, input [1:0] d,
                     output [1:0] q, output [1:0] p);
  reg [1:0] a;
  reg [1:0] b;
  always @(posedge clock) a <= reset ? 2'd0 : d;
  always @(posedge clock_b) b <= a;
  assign q = a;
  assign p = b ^ {2{clock_b & en}};
endmodule
