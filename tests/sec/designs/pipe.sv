// Two registers with a reset in a row. With the reset at 1, no logic reads
// `a`: the reset sets `b`. The reset probe must still find the reset of `a`.
module pipe(input clock, input reset, input [3:0] d, output [3:0] q);
  reg [3:0] a;
  reg [3:0] b;
  always @(posedge clock) begin
    if (reset) begin
      a <= 4'h0;
      b <= 4'h0;
    end else begin
      a <= d;
      b <= a;
    end
  end
  assign q = b;
endmodule
