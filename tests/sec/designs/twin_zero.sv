// The behavior of `twin.sv` from cycle 1 on: `q` is 0 in each cycle.
module twin(input clock, input reset, input [3:0] d, output [3:0] q);
  assign q = 4'h0;
endmodule
