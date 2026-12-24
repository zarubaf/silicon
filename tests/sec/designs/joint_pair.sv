// A reset that sets `st` to `{d, ~d}`: `q` is 1 in cycle 1.
module joint_pair(input clock, input reset, input d, output q);
  reg [1:0] st;
  always @(posedge clock) if (reset) st <= {d, ~d};
  assign q = st[1] ^ st[0];
endmodule
