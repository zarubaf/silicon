// A table with an element of 3 bits in an array of 4-bit elements. The
// pattern extends it, and a concatenation would not, so the text stays.
module lookup(input clock, input reset, input [1:0] i, output [3:0] q);
  wire [3:0][3:0] t = '{4'h3, 4'hA, 3'h5, 4'h9};
  reg [3:0] r;
  always @(posedge clock) r <= reset ? 4'h0 : t[i];
  assign q = r;
endmodule
