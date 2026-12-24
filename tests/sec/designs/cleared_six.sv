// A mutant of `cleared.sv`: the reset writes 6 into the word 1.
module cleared(input clock, input reset, input ra, input wa, input [3:0] d, input we, output [3:0] q);
  reg [3:0] cell [0:1];
  always @(posedge clock) begin : put
    if (reset) begin
      cell[0] <= 4'd5;
      cell[1] <= 4'd6;
    end else if (we) cell[wa] <= d;
  end
  assign q = cell[ra];
endmodule
