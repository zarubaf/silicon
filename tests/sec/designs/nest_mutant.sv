// `nest.sv` with another update of the register above the child.
module stage(input clock, input [3:0] d, input en, output [3:0] q);
  reg [3:0] h;
  always @(posedge clock) if (en) h <= d;
  assign q = h;
endmodule
module shell(input clock, input [3:0] d, output [3:0] q, output [3:0] l);
  reg [3:0] last;
  stage u (.clock(clock), .d(d), .en(d[0]), .q(q));
  always @(posedge clock) last <= q;
  assign l = last;
endmodule
module nest(input clock, input reset, input [3:0] a, output [3:0] y);
  reg [3:0] seen;
  wire [3:0] o, l;
  shell m (.clock(clock), .d(a + seen), .q(o), .l(l));
  always @(posedge clock) seen <= reset ? 4'd0 : seen ^ o ^ l ^ {3'd0, &o};
  assign y = seen;
endmodule
