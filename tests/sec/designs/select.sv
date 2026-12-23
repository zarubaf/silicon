// A `case` statement: Yosys reads it as a `$pmux`, which gives an `x` when
// two selects are 1.
module select(input clock, input reset, input [1:0] sel, input [3:0] d, output reg q);
  always @* begin
    case (sel)
      2'd0: q = d[0];
      2'd1: q = d[1];
      2'd2: q = d[2];
      default: q = d[3];
    endcase
  end
endmodule
