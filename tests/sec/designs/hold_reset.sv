// The register of `hold.sv` with a reset input that clears it.
module hold(input clock, input reset, input en, input [3:0] d, output [3:0] q);
  reg [3:0] st;
  always @(posedge clock) if (reset) st <= 4'h0; else if (en) st <= d;
  assign q = st;
endmodule
