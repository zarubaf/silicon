// The register of `hold.sv` with a second register with no reset. The output
// is 0 until `seen` is 1, so it depends on the power-on value of `seen`.
module hold(input clock, input en, input [3:0] d, output [3:0] q);
  reg [3:0] st;
  reg seen;
  always @(posedge clock) begin
    if (en) st <= d;
    seen <= 1'b1;
  end
  assign q = seen ? st : 4'h0;
endmodule
