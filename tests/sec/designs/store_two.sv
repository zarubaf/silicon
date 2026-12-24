// Two registers of storage with no reset.
module store_two(input clock, input reset, input en, input [3:0] d, output [3:0] q);
  reg [3:0] a, b;
  always @(posedge clock)
    if (en) begin
      a <= d;
      b <= d;
    end
  assign q = a ^ b;
endmodule
