// A counter with an enable and a reset, and a word of storage with no reset.
module unit(input clock, input reset, input en, input [3:0] d, output [3:0] q, output [3:0] s);
  reg [3:0] cnt;
  reg [3:0] st;
  always @(posedge clock) begin
    if (reset) cnt <= 4'h0;
    else if (en) cnt <= cnt + 4'h1;
    if (en) st <= d;
  end
  assign q = cnt;
  assign s = st;
endmodule
