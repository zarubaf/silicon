// A memory of four words with a write mask for each bit.
module lanes(input clock, input reset, input [1:0] ra, input [1:0] wa, input [3:0] d, input [3:0] m, output [3:0] q);
  reg [3:0] word [0:3];
  integer b;
  always @(posedge clock)
    for (b = 0; b < 4; b = b + 1)
      if (m[b]) word[wa][b] <= d[b];
  assign q = word[ra];
endmodule
