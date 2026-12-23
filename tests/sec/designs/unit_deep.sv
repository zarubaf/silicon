// `unit` with another step of the counter from the value 9, which needs 10 cycles.
module unit_deep(input clock, input reset, input en, input [3:0] d, output [3:0] q, output [3:0] s);
  reg [3:0] cnt;
  reg [3:0] st;
  always @(posedge clock) begin
    if (reset) cnt <= 4'h0;
    else if (en) cnt <= cnt + (cnt == 4'h9 ? 4'h2 : 4'h1);
    if (en) st <= d;
  end
  assign q = cnt;
  assign s = st;
endmodule
