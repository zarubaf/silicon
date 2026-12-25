// The pairs `slice_*`: one packed word against one register for each field.
// The word `w` of `slice_word` packs three fields: `c` in bit 9, `d` in bits 8 to 1, and `e` in
// bit 0. No register has a reset, so the power-on values show in cycle 0.
module slice_word (
  input clock, input reset, input en,
  input in_c, input [7:0] in_d, input in_e,
  output out_c, output [7:0] out_d, output out_e
);
  reg [9:0] w;
  always @(posedge clock) if (en) w <= {in_c, in_d, in_e};
  assign {out_c, out_d, out_e} = w;
endmodule
// The three fields in three registers, and a field `f` of three bits that `slice_word` lacks and
// that no output shows. MUTANT 1 loads `c` from `in_e`. MUTANT 2 inverts `c`. MUTANT 3 shows `f`
// in `out_d`. MUTANT 4 inverts `f`.
module slice_fields #(parameter MUTANT = 0) (
  input clock, input reset, input en,
  input in_c, input [7:0] in_d, input in_e,
  output out_c, output [7:0] out_d, output out_e
);
  reg c, e;
  reg [7:0] d;
  reg [2:0] f;
  always @(posedge clock) if (en) begin
    c <= MUTANT == 1 ? in_e : MUTANT == 2 ? ~in_c : in_c;
    d <= in_d;
    e <= in_e;
    f <= MUTANT == 4 ? ~in_d[2:0] : in_d[2:0];
  end
  assign out_c = c;
  assign out_d = MUTANT == 3 ? d ^ {5'd0, f} : d;
  assign out_e = e;
endmodule
`define SLICE_FIELDS_TOP(name, mutant) \
module name ( \
  input clock, input reset, input en, \
  input in_c, input [7:0] in_d, input in_e, \
  output out_c, output [7:0] out_d, output out_e \
); \
  slice_fields #(.MUTANT(mutant)) u (.*); \
endmodule
`SLICE_FIELDS_TOP(slice_fields_0, 0)
`SLICE_FIELDS_TOP(slice_fields_1, 1)
`SLICE_FIELDS_TOP(slice_fields_2, 2)
`SLICE_FIELDS_TOP(slice_fields_3, 3)
`SLICE_FIELDS_TOP(slice_fields_4, 4)
// A register of four bits with an asynchronous reset to `0110`.
module slice_async_word (input clock, input reset, input en, input [3:0] in, output [3:0] out);
  reg [3:0] a;
  always @(posedge clock or posedge reset) if (reset) a <= 4'b0110; else if (en) a <= in;
  assign out = a;
endmodule
// The two halves of `a` in two registers. The high half resets to HIGH.
module slice_async_halves #(parameter HIGH = 2'b01) (
  input clock, input reset, input en, input [3:0] in, output [3:0] out
);
  reg [1:0] h, l;
  always @(posedge clock or posedge reset) if (reset) h <= HIGH; else if (en) h <= in[3:2];
  always @(posedge clock or posedge reset) if (reset) l <= 2'b10; else if (en) l <= in[1:0];
  assign out = {h, l};
endmodule
module slice_async_self (input clock, input reset, input en, input [3:0] in, output [3:0] out);
  slice_async_halves #(.HIGH(2'b01)) u (.*);
endmodule
module slice_async_value (input clock, input reset, input en, input [3:0] in, output [3:0] out);
  slice_async_halves #(.HIGH(2'b11)) u (.*);
endmodule
