// The child of `guard_late.sv`, and a parent that gives it its reset with no register.
module guard(input clock, input reset, input [3:0] d, output [3:0] o);
  reg ok;
  always @(posedge clock) ok <= reset ? 1'b1 : ok;
  assign o = (ok | reset) ? d : ~d;
endmodule
module late(input clock, input reset, input [3:0] a, output [3:0] y);
  reg rq;
  always @(posedge clock) rq <= reset;
  guard u (.clock(clock), .reset(reset), .d(a), .o(y));
endmodule
