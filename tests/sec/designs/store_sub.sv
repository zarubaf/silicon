// `store_add` with `d - 15` in place of `d + 1`.
module store_sub(input clock, input reset, input en, input [3:0] d, output [3:0] q);
  reg [3:0] st;
  always @(posedge clock) if (en) st <= d - 4'hf;
  assign q = st;
endmodule
