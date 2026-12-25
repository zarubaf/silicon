// The parent of `outer.sv` with another text of the child: it holds the value plus 1.
module stage(input clock, input [3:0] d, input en, output [3:0] q);
  reg [3:0] h;
  always @(posedge clock) if (en) h <= d + 4'd1;
  assign q = h;
endmodule
module outer(input clock, input reset, input [3:0] a, input go, output [3:0] y);
  reg [3:0] acc;
  wire [3:0] o;
  stage u (.clock(clock), .d(a ^ acc), .en(go), .q(o));
  always @(posedge clock) acc <= reset ? 4'd0 : acc + o;
  assign y = acc;
endmodule
