// The pairs `slice_offset*`, `slice_negative*`, and `slice_memory_offset`: a range of a map line
// counts in the declared indices of its register, and a word of a memory has its declared address.
// `slice_offset` declares its word as `[8:1]`, and `slice_negative` as `signed [3:-4]`.
module slice_offset (input clock, input reset, input en, input [7:0] in, output [7:0] out);
  reg [8:1] w;
  always @(posedge clock) if (en) w <= in;
  assign out = w;
endmodule
module slice_negative (input clock, input reset, input en, input [7:0] in, output [7:0] out);
  reg signed [3:-4] s;
  always @(posedge clock) if (en) s <= in;
  assign out = s;
endmodule
// The two halves of the word in two registers.
module slice_halves (input clock, input reset, input en, input [7:0] in, output [7:0] out);
  reg [3:0] hi, lo;
  always @(posedge clock) if (en) {hi, lo} <= in;
  assign out = {hi, lo};
endmodule
// A memory with the addresses 4 and 5, against two registers.
module slice_memory_offset (
  input clock, input reset, input we, input a, input b, input [7:0] in, output [7:0] out
);
  reg [7:0] m [4:5];
  always @(posedge clock) if (we) m[{2'b10, a}] <= in;
  assign out = m[{2'b10, b}];
endmodule
module slice_memory_words (
  input clock, input reset, input we, input a, input b, input [7:0] in, output [7:0] out
);
  reg [7:0] r4, r5;
  always @(posedge clock) if (we && !a) r4 <= in;
  always @(posedge clock) if (we && a) r5 <= in;
  assign out = b ? r5 : r4;
endmodule
