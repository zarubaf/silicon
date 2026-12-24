// Storage that the reset enables: `st` loads `d` in each reset cycle.
module store_enable(input clock, input reset, input en, input [3:0] d, output [3:0] q);
  reg [3:0] st;
  always @(posedge clock) if (en | reset) st <= d;
  assign q = st;
endmodule
