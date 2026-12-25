// An adder before a register, and the same adder after it. From cycle 1 on,
// `q` is `d + 1` of the cycle before in both modules. The register holds
// `d + 1` in the first module and `d` in the second.
module retime_before(input clock, input [3:0] d, output [3:0] q);
  reg [3:0] r;
  always_ff @(posedge clock) r <= d + 4'h1;
  assign q = r;
endmodule

module retime_after(input clock, input [3:0] d, output [3:0] q);
  reg [3:0] r;
  always_ff @(posedge clock) r <= d;
  assign q = r + 4'h1;
endmodule
