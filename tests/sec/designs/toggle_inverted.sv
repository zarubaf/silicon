// `toggle.sv` with the inverse in the register: the reset value is 15, and
// the output inverts the register. The outputs equal those of `toggle.sv`.
module toggle(input clock, input reset, input [3:0] d, output [3:0] q);
  reg [3:0] r;
  always @(posedge clock) r <= reset ? 4'hf : r ^ d;
  assign q = reset ? 4'h0 : ~r;
endmodule
