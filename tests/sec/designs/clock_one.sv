// Designs with one clock for the pair `clock_data_one`. The register `r`
// loads `d` where `en` is 1, and it has a synchronous reset.
module clock_one_plain(input clock, input reset, input en, input [1:0] d, output [1:0] q);
  reg [1:0] r;
  always @(posedge clock) if (reset) r <= 2'd0; else if (en) r <= d;
  assign q = r;
endmodule

// The output is 0 where the clock is 1. It differs from `clock_one_plain` in
// each cycle in which the clock is 1 and `r` is not 0.
module clock_one_gated(input clock, input reset, input en, input [1:0] d, output [1:0] q);
  reg [1:0] r;
  always @(posedge clock) if (reset) r <= 2'd0; else if (en) r <= d;
  assign q = r & {2{~clock}};
endmodule
