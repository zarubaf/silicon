// A counter that the reset starts at 0 and that wraps at 3. The values 4 to
// 15 are unreachable, and they count up to 15. Thus `bad` is 0 after a reset,
// and a state with no reset before it needs 11 cycles to make `bad` 1.
module chain(input clock, input reset, output bad);
  reg [3:0] cnt;
  always @(posedge clock)
    if (reset || cnt == 4'h3) cnt <= 4'h0;
    else cnt <= cnt + 4'h1;
  assign bad = cnt == 4'hf;
endmodule
