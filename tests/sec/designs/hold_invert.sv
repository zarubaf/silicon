// The register of `hold.sv` that stores the inverted input.
module hold(input clock, input en, input [3:0] d, output [3:0] q);
  reg [3:0] st;
  always @(posedge clock) if (en) st <= ~d;
  assign q = st;
endmodule
