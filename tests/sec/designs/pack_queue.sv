// A queue of two words with the rules of the `Queue` of Chisel. Each word packs three fields
// `{last, data, flag}`, with the first field `flag` in the low bit, and the words have no reset.
// With MUTANT 1, a write puts `last` into the bit of `flag`.
module pack_queue #(parameter MUTANT = 0) (
  input clock, input reset,
  input enq_valid, input enq_flag, input [7:0] enq_data, input enq_last, output enq_ready,
  output deq_valid, output deq_flag, output [7:0] deq_data, output deq_last, input deq_ready,
  output [1:0] count
);
  reg in_at, out_at, up;
  wire level = in_at == out_at;
  wire none = level && !up;
  wire all = level && up;
  assign enq_ready = !all;
  wire put = enq_valid && enq_ready;
  wire take = deq_ready && !none;
  assign deq_valid = !none;
  reg [9:0] word [0:1];
  wire [9:0] entry = {enq_last, enq_data, MUTANT == 1 ? enq_last : enq_flag};
  always @(posedge clock) if (put) word[in_at] <= entry;
  assign {deq_last, deq_data, deq_flag} = word[out_at];
  assign count = all ? 2'd2 : {1'b0, in_at ^ out_at};
  always @(posedge clock) in_at <= reset ? 1'b0 : in_at ^ put;
  always @(posedge clock) out_at <= reset ? 1'b0 : out_at ^ take;
  always @(posedge clock) if (reset || put != take) up <= put && !reset;
endmodule
module pack_queue_mutant (
  input clock, input reset,
  input enq_valid, input enq_flag, input [7:0] enq_data, input enq_last, output enq_ready,
  output deq_valid, output deq_flag, output [7:0] deq_data, output deq_last, input deq_ready,
  output [1:0] count
);
  pack_queue #(.MUTANT(1)) u (.*);
endmodule
