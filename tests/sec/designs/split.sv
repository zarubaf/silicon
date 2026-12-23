// The behavior of `unit` in another structure and with other names: the
// storage is in a child, the reset is a multiplexer before the register, and
// the counter adds the enable. `last_q` and `valid_q` have no reset, and no
// output reads them.
module store(input clk, input en, input [3:0] d, output [3:0] q);
  reg [3:0] mem_q;
  reg [3:0] last_q;
  reg valid_q;
  always @(posedge clk) begin
    if (en) mem_q <= d;
    last_q <= d;
    valid_q <= en;
  end
  assign q = mem_q;
endmodule

module split(input clk, input rst, input en, input [3:0] d, output reg [3:0] q, output [3:0] s);
  wire [3:0] next = q + {3'b000, en};
  always @(posedge clk) q <= rst ? 4'h0 : next;
  store u (.clk(clk), .en(en), .d(d), .q(s));
endmodule
