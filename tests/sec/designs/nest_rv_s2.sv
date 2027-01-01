// The subject of the pairs `nest_c1*` (the review of the nested proofs, #801): the subject levels nt, np, nq of nest_s.sv with the same names, and a
// leaf ng whose body is the mutant ng_m of nest_s.sv under the name ng.
module ng(input clock, input reset, input [3:0] d, input en, output [3:0] q);
  reg [3:0] s;
  always @(posedge clock) s <= reset ? 4'd0 : s + (en ? d : 4'd1);
  assign q = s;
endmodule
module nq(input clock, input reset, input [3:0] x, input e, output [3:0] y);
  wire [3:0] q;
  reg [3:0] h;
  ng g(.clock(clock), .reset(reset), .d(x), .en(e), .q(q));
  always @(posedge clock) h <= reset ? 4'd0 : x ^ q;
  assign y = q + h;
endmodule
module np(input clock, input reset, input [3:0] a, input b, output [3:0] z);
  wire [3:0] y;
  reg c;
  nq q(.clock(clock), .reset(reset), .x(a), .e(b && !c), .y(y));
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
