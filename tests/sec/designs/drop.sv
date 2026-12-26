// The pairs `drop_*`: an output with no partner leaves the claim only with a `drop` line (the
// design of the Chipyard equivalence, section 4.16).

// An accumulator with two outputs.
module d_two(input clock, input reset, input [3:0] a, output [3:0] y, output [3:0] z);
  reg [3:0] r;
  always @(posedge clock) r <= reset ? 4'd0 : r + a;
  assign y = r;
  assign z = r ^ a;
endmodule

// `d_two` with the second output under another name and with another value.
module d_renamed(input clock, input reset, input [3:0] a, output [3:0] y, output [3:0] z2);
  reg [3:0] r;
  always @(posedge clock) r <= reset ? 4'd0 : r + a;
  assign y = r;
  assign z2 = ~(r ^ a);
endmodule

// `d_two` with no second output.
module d_one(input clock, input reset, input [3:0] a, output [3:0] y);
  reg [3:0] r;
  always @(posedge clock) r <= reset ? 4'd0 : r + a;
  assign y = r;
endmodule
