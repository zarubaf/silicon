// `lanes.sv` with the mask ignored when any of its bits is 1.
module lanes(input clock, input reset, input [1:0] ra, input [1:0] wa, input [3:0] d, input [3:0] m, output [3:0] q);
  reg [3:0] word [0:3];
  always @(posedge clock) if (|m) word[wa] <= d;
  assign q = word[ra];
endmodule
