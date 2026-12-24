// `through_zero` with a reset of `y` to 1.
module through_one(input clock, input reset, input d, output q);
  reg y, st;
  always @(posedge clock) begin
    y <= reset ? 1'b1 : d;
    st <= y;
  end
  assign q = st;
endmodule
