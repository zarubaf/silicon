// Two registers that the reset loads from the one input `d`.
module load_two(input clock, input reset, input en, input [3:0] d, output [3:0] q);
  reg [3:0] a, b;
  always @(posedge clock)
    if (reset | en) begin
      a <= d;
      b <= d;
    end
  assign q = a ^ b;
endmodule
