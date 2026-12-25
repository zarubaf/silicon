// The text of `step_one.sv` with the macro 2.
`define STEP 4'd2
module tally(input clock, input reset, input up, output [3:0] q);
  reg [3:0] c;
  always @(posedge clock) c <= reset ? 4'd0 : (up ? c + `STEP : c);
  assign q = c;
endmodule
module count(input clock, input reset, input up, output [3:0] q);
  tally u (.clock(clock), .reset(reset), .up(up), .q(q));
endmodule
