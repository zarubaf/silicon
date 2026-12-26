// The other text of `dup_xor.sv`, with the same function.
module cx(input [3:0] d, output [3:0] q);
  assign q = ~(~d ^ 4'h5);
endmodule
