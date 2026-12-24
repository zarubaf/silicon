// Storage with a reset that acts only from cycle 1 on: `started` has a free
// value in cycle 0, so the value of `st` in cycle 1 is free.
module late_reset(input clock, input reset, input en, input [3:0] d, output [3:0] q);
  reg started;
  reg [3:0] st;
  always @(posedge clock) begin
    started <= 1'b1;
    if (reset & started) st <= 4'd5;
    else if (en) st <= d;
  end
  assign q = st;
endmodule
