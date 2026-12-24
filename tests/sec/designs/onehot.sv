// A `case` statement with `parallel_case`: Yosys reads it as a `$pmux` with
// two selects that can both be 1.
module onehot(input clock, input reset, input [1:0] s, input [1:0] d, output reg q);
  always @* begin
    q = 1'b0;
    (* parallel_case *)
    case (1'b1)
      s[0]: q = d[0];
      s[1]: q = d[1];
    endcase
  end
endmodule
