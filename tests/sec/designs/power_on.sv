// The update of `st` in cycle 0 reads `y`, which holds its free start value
// in cycle 0 and its reset value 0 after it. Thus `q` is `~y` of the start
// state in cycle 1, and 1 later. The reset does not set `st`.
module power_on(input clock, input reset, input d, output q);
  reg y;
  reg [1:0] st;
  always @(posedge clock) begin
    y <= reset ? 1'b0 : y;
    st <= {d ^ y, ~d};
  end
  assign q = st[1] ^ st[0];
endmodule
