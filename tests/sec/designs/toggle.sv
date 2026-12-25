// A register that toggles with `d` and has the reset value 0. The output is 0
// in a reset cycle.
module toggle(input clock, input reset, input [3:0] d, output [3:0] q);
  reg [3:0] r;
  always @(posedge clock) r <= reset ? 4'h0 : r ^ d;
  assign q = reset ? 4'h0 : r;
endmodule
