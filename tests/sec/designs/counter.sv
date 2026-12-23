// The behavior of `counter.si` for 8 bits, written by hand in another
// structure: the counter adds the enable, and the reset is a multiplexer.
module counter(input clk, input rst, input enable, output [7:0] value, output full);
  reg [7:0] cnt_q;
  wire [7:0] sum = cnt_q + {7'h00, enable};
  always @(posedge clk) cnt_q <= rst ? 8'h00 : sum;
  assign value = cnt_q;
  assign full = &cnt_q;
endmodule
