// The subject of the pairs `nest_c2*` (the review of the nested proofs, #801): the subject levels of nest_s.sv with a parameter `K` that the top
// passes down to the leaf. With K = 0 each level is the module of nest_s.sv.
module ng #(parameter [3:0] K = 4'd0) (input clock, input reset, input [3:0] d, input en, output [3:0] q);
  reg [3:0] s;
  always @(posedge clock) s <= reset ? 4'd0 : s + (en ? d : K);
  assign q = s;
endmodule
module nq #(parameter [3:0] K = 4'd0) (input clock, input reset, input [3:0] x, input e, output [3:0] y);
  wire [3:0] q;
  reg [3:0] h;
  ng #(.K(K)) g(.clock(clock), .reset(reset), .d(x), .en(e), .q(q));
  always @(posedge clock) h <= reset ? 4'd0 : x ^ q;
  assign y = q + h;
endmodule
module np #(parameter [3:0] K = 4'd0) (input clock, input reset, input [3:0] a, input b, output [3:0] z);
  wire [3:0] y;
  reg c;
  nq #(.K(K)) q(.clock(clock), .reset(reset), .x(a), .e(b && !c), .y(y));
  always @(posedge clock) c <= reset ? 1'b0 : c ^ 1'b1;
  assign z = c ? ~y : y;
endmodule
module nt(input clock, input reset, input [3:0] a, input b, output [3:0] z, output w);
  wire [3:0] u;
  reg v;
  np p(.clock(clock), .reset(reset), .a(a), .b(b), .z(u));
  always @(posedge clock) v <= reset ? 1'b0 : u[0] ^ u[1] ^ u[2] ^ u[3];
  assign z = u;
  assign w = v;
endmodule
// The top sets K = 1 only at the instance of the second level.
module nt_k1(input clock, input reset, input [3:0] a, input b, output [3:0] z, output w);
  wire [3:0] u;
  reg v;
  np #(.K(4'd1)) p(.clock(clock), .reset(reset), .a(a), .b(b), .z(u));
  always @(posedge clock) v <= reset ? 1'b0 : u[0] ^ u[1] ^ u[2] ^ u[3];
  assign z = u;
  assign w = v;
endmodule
