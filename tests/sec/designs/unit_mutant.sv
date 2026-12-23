// `unit` with another step of the counter.
module unit_mutant(input clock, input reset, input en, input [3:0] d, output [3:0] q, output [3:0] s);
  reg [3:0] cnt;
  reg [3:0] st;
  always @(posedge clock) begin
    if (reset) cnt <= 4'h0;
    else if (en) cnt <= cnt + 4'h2;
    if (en) st <= d;
  end
  assign q = cnt;
  assign s = st;
endmodule
