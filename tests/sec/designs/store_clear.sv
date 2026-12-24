// Storage with a reset to 0. For the state 0, the reset value equals the
// value that the register holds.
module store_clear(input clock, input reset, input en, input [3:0] d, output [3:0] q);
  reg [3:0] st;
  always @(posedge clock)
    if (reset) st <= 4'd0;
    else if (en) st <= d;
  assign q = st;
endmodule
