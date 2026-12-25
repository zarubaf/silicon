// `upper.sv` with 0 in place of the two upper bits of the output.
module upper(input clock, input reset, input [3:0] d, output [3:0] q);
  reg [3:0] r;
  always @(posedge clock) r <= {2'b00, d[1:0]};
  assign q = {2'b00, r[1:0]};
endmodule
