// The table of `table.sv` as an unpacked array. Yosys reads its pattern,
// and its reading has a constant with an `x`.
module lookup(input clock, input reset, input [1:0] i, output [3:0] q);
  wire [3:0] t [3:0] = '{4'h3, 4'hA, 4'h5, 4'h9};
  reg [3:0] r;
  always @(posedge clock) r <= reset ? 4'h0 : t[i];
  assign q = r;
endmodule
