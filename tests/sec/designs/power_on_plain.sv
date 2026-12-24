// `power_on` with no `y`: `q` is 1 in each cycle from cycle 1 on.
module power_on_plain(input clock, input reset, input d, output q);
  reg [1:0] st;
  always @(posedge clock) st <= {d, ~d};
  assign q = st[1] ^ st[0];
endmodule
