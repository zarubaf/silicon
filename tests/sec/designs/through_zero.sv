// Storage `st` that loads `y`, and `y` has a reset to 0. The reset does not
// set `st` in cycle 0, but `st` holds the reset value of `y` in cycle 2.
module through_zero(input clock, input reset, input d, output q);
  reg y, st;
  always @(posedge clock) begin
    y <= reset ? 1'b0 : d;
    st <= y;
  end
  assign q = st;
endmodule
