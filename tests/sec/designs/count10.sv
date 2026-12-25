// A counter from 0 to 9, and a copy that tests for 9 with `>=`. The two are
// equal in each reachable state, 0 to 9, and differ in the state 10: the
// first one counts to 11, and the copy goes to 0.
module count10(input clock, input reset, input en, output [3:0] q);
  reg [3:0] c;
  always_ff @(posedge clock)
    if (reset) c <= 4'd0;
    else if (en) c <= c == 4'd9 ? 4'd0 : c + 4'd1;
  assign q = c;
endmodule

module count10_ge(input clock, input reset, input en, output [3:0] q);
  reg [3:0] c;
  always_ff @(posedge clock)
    if (reset) c <= 4'd0;
    else if (en) c <= c >= 4'd9 ? 4'd0 : c + 4'd1;
  assign q = c;
endmodule
