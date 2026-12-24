// A reset that sets `st` to `{d ^ y, ~d}`: each bit alone can be 0 or 1 in
// cycle 1, and `y` is free in cycle 0, so `q` can be 0 or 1 in cycle 1.
module joint_reset(input clock, input reset, input d, output q);
  reg y;
  reg [1:0] st;
  always @(posedge clock) begin
    y <= reset ? 1'b0 : y;
    if (reset) st <= {d ^ y, ~d};
  end
  assign q = st[1] ^ st[0];
endmodule
