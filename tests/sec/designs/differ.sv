// Two registers that follow two inputs, and the difference of them in the
// two orders. The two modules differ when `a` and `b` differ.
module differ_ab(input clock, input [3:0] d, input [3:0] e, output [3:0] q);
  reg [3:0] a, b;
  always_ff @(posedge clock) begin
    a <= d;
    b <= e;
  end
  assign q = a - b;
endmodule

module differ_ba(input clock, input [3:0] d, input [3:0] e, output [3:0] q);
  reg [3:0] a, b;
  always_ff @(posedge clock) begin
    a <= d;
    b <= e;
  end
  assign q = b - a;
endmodule
