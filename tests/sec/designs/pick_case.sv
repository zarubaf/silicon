// `pick` with a mutant item of the `case` statement: `d[1:0]`.
// A dynamic bit select and a `case` statement. The index `sel` can leave the
// width of `d`, and the guard hides the value there. The register `idx` stays
// inside the width after a reset.
module pick_case(input clock, input reset, input [2:0] d, input [1:0] sel, input [1:0] op,
  output q, output reg [1:0] r);
  reg [1:0] idx;
  always @(posedge clock)
    if (reset || idx == 2'd2) idx <= 2'd0;
    else idx <= idx + 2'd1;
  assign q = (sel == 2'd3 ? 1'b0 : d[sel]) ^ d[idx];
  always @*
    case (op)
      2'd0: r = {d[0], q};
      2'd1: r = d[1:0];
      2'd2: r = {q, d[idx]};
      default: r = 2'b00;
    endcase
endmodule
