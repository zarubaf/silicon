// The pairs `proof_dup/*`: two pairs with one name, and a parent that names it.
module cx(input [3:0] d, output [3:0] q);
  assign q = d ^ 4'h5;
endmodule
