// A mutant of `cleared.sv`: the reset writes 6 into the word 1.
module cleared(input clock, input reset, input ra, input wa, input [3:0] d, input we, output [3:0] q);
  reg [3:0] word [0:1];
  always @(posedge clock) begin : put
    if (reset) begin
      word[0] <= 4'd5;
      word[1] <= 4'd6;
    end else if (we) word[wa] <= d;
  end
  assign q = word[ra];
endmodule
