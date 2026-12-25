// `pick` with a mutant select inside the width: `d[2 - sel]`.
// A dynamic bit select and a `case` statement. The index `sel` can leave the
// width of `d`, and the guard hides the value there. The register `idx` stays
// inside the width after a reset. In a reset cycle, the outputs are 0, so
// the output of cycle 0 does not read `d` at the power-on value of `idx`.
module pick_index(input clock, input reset, input [2:0] d, input [1:0] sel, input [1:0] op,
  output q, output reg [1:0] r);
  reg [1:0] idx;
  always @(posedge clock)
    if (reset || idx == 2'd2) idx <= 2'd0;
    else idx <= idx + 2'd1;
  assign q = ~reset & ((sel == 2'd3 ? 1'b0 : d[2'd2 - sel]) ^ d[idx]);
  always @*
    if (reset) r = 2'b00;
    else case (op)
      2'd0: r = {d[0], q};
      2'd1: r = d[2:1];
      2'd2: r = {q, d[idx]};
      default: r = 2'b00;
    endcase
endmodule
