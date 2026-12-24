// A register with an enable and no reset, as a clock crossing register.
module hold(input clock, input en, input [3:0] d, output [3:0] q);
  reg [3:0] st;
  always @(posedge clock) if (en) st <= d;
  assign q = st;
endmodule
