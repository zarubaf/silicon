// The table of `table.sv` as a chain of selections.
module lookup(input clock, input reset, input [1:0] i, output [3:0] q);
  wire [3:0] t = i == 2'd3 ? 4'hC : i == 2'd2 ? 4'h8 : i == 2'd1 ? 4'hE : 4'h6;
  reg [3:0] r;
  always @(posedge clock) r <= reset ? 4'h0 : t;
  assign q = r;
endmodule
