// A reset of `st` to 5 in each cycle with the reset at 1, as arithmetic.
// The constant propagation of Yosys does not see it.
module hidden_sub(input clock, input reset, input en, input [3:0] d, output [3:0] q);
  reg [3:0] st;
  wire [3:0] n = en ? d : st;
  always @(posedge clock) st <= (n - (reset ? n : 4'd0)) + (reset ? 4'd5 : 4'd0);
  assign q = st;
endmodule
