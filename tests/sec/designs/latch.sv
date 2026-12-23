// A latch.
module latch(input clock, input reset, input en, input d, output reg q);
  always @* if (en) q = d;
endmodule
