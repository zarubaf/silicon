// A memory.
module array(input clock, input reset, input [1:0] a, input [3:0] d, input we, output [3:0] q);
  reg [3:0] words [0:3];
  always @(posedge clock) if (we) words[a] <= d;
  assign q = words[a];
endmodule
