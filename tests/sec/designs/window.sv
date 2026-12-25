// The pairs `window_*`: a memory of three words with an index of two bits. The index has a reset,
// and its power-on value can be 3, outside the memory. A read there in cycle 0 has no driver, so
// it is a free value of each cycle (the design, section 4.5). `dup` shows the same word as `out`.
// `held` shows a register `h` that keeps `out`, and with GATE the reset clears `h`.
module window_memory #(parameter GATE = 1) (
  input clock, input reset, input we, input step, input [7:0] d,
  output [7:0] out, output [7:0] dup, output [7:0] held
);
  reg [1:0] p;
  reg [7:0] m [0:2];
  reg [7:0] h;
  always @(posedge clock) p <= reset ? 2'd0 : !step ? p : p == 2'd2 ? 2'd0 : p + 2'd1;
  always @(posedge clock) if (we) m[p] <= d;
  always @(posedge clock) h <= GATE != 0 && reset ? 8'd0 : out;
  assign out = m[p];
  assign dup = m[p];
  assign held = h;
endmodule
// The same queue with one register for each word. A read outside the words gives the word 0.
// MUTANT 1 reads the word 0 also at the index 2.
module window_slots #(parameter GATE = 1, parameter MUTANT = 0) (
  input clock, input reset, input we, input step, input [7:0] d,
  output [7:0] out, output [7:0] dup, output [7:0] held
);
  reg [1:0] p;
  reg [7:0] s0, s1, s2;
  reg [7:0] h;
  always @(posedge clock) p <= reset ? 2'd0 : !step ? p : p == 2'd2 ? 2'd0 : p + 2'd1;
  always @(posedge clock) if (we && p == 2'd0) s0 <= d;
  always @(posedge clock) if (we && p == 2'd1) s1 <= d;
  always @(posedge clock) if (we && p == 2'd2) s2 <= d;
  always @(posedge clock) h <= GATE != 0 && reset ? 8'd0 : out;
  assign out = p == 2'd1 ? s1 : p == 2'd2 && MUTANT == 0 ? s2 : s0;
  assign dup = out;
  assign held = h;
endmodule
`define WINDOW_TOP(name, unit, parameters) \
module name ( \
  input clock, input reset, input we, input step, input [7:0] d, \
  output [7:0] out, output [7:0] dup, output [7:0] held \
); \
  unit parameters u (.*); \
endmodule
`WINDOW_TOP(window_memory_open, window_memory, #(.GATE(0)))
`WINDOW_TOP(window_slots_open, window_slots, #(.GATE(0)))
`WINDOW_TOP(window_slots_mutant, window_slots, #(.MUTANT(1)))
// A register on the second clock with no reset, and an output that shows it. MUTANT 1 inverts
// the output.
module window_clocks #(parameter MUTANT = 0) (
  input clock, input clock_b, input reset, input [3:0] d, output [3:0] o
);
  reg [3:0] q;
  always @(posedge clock_b) q <= d;
  assign o = MUTANT != 0 ? ~q : q;
endmodule
module window_clocks_mutant (input clock, input clock_b, input reset, input [3:0] d, output [3:0] o);
  window_clocks #(.MUTANT(1)) u (.*);
endmodule
// An output that differs whenever the reset is 1. The reset is free after cycle 0, so the
// difference shows after the window too.
module window_pass (input clock, input reset, input [3:0] d, output [3:0] o);
  assign o = d;
endmodule
module window_reset_held (input clock, input reset, input [3:0] d, output [3:0] o);
  assign o = reset ? ~d : d;
endmodule
