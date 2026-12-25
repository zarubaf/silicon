// A register whose two upper bits get 0 in each update. They show their
// power-on value in cycle 0 only.
module upper(input clock, input reset, input [3:0] d, output [3:0] q);
  reg [3:0] r;
  always @(posedge clock) r <= {2'b00, d[1:0]};
  assign q = r;
endmodule
