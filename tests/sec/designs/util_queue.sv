// A queue with the rules of the `Queue` of Chisel: D words of 8 bits and the options FLOW and
// PIPE. The words have no reset, as the memory of the Chisel queue. D is a power of two. With
// MUTANT 1, a reset cancels a write. With MUTANT 2, an entry that flows through also enters. With
// MUTANT 3, PIPE has no effect.
module util_queue #(parameter D = 2, parameter FLOW = 0, parameter PIPE = 0, parameter MUTANT = 0) (
  input clock, input reset,
  input enq_valid, input [7:0] enq_data, output enq_ready,
  output deq_valid, output [7:0] deq_data, input deq_ready,
  output [$clog2(D + 1) - 1:0] count
);
  localparam A = D > 1 ? $clog2(D) : 1;
  reg [A - 1:0] in_at, out_at;
  reg up;
  wire level = D == 1 || in_at == out_at;
  wire none = level && !up;
  wire all = level && up;
  wire through = FLOW != 0 && none;
  assign enq_ready = !all || (PIPE != 0 && MUTANT != 3 && deq_ready);
  wire put = enq_valid && enq_ready && !(through && deq_ready && MUTANT != 2);
  wire take = deq_ready && !none;
  assign deq_valid = through ? enq_valid : !none;
  wire [7:0] head;
  assign deq_data = through ? enq_data : head;
  wire [A - 1:0] gap = in_at - out_at;
  assign count = all ? D : (D == 1 ? 0 : gap);
  wire write = put && !(MUTANT == 1 && reset);
  // One word is a register, so Yosys reads no memory with one word.
  generate
    if (D == 1) begin : one
      reg [7:0] word;
      always @(posedge clock) if (write) word <= enq_data;
      assign head = word;
    end else begin : many
      reg [7:0] word [0:D - 1];
      always @(posedge clock) if (write) word[in_at] <= enq_data;
      assign head = word[out_at];
    end
  endgenerate
  // The indices and the flag `up` reset, and a word does not.
  always @(posedge clock) in_at <= reset ? 0 : in_at + put;
  always @(posedge clock) out_at <= reset ? 0 : out_at + take;
  always @(posedge clock) if (reset || put != take) up <= put && !reset;
endmodule
// The tops of the pairs `util_queue_*`.
`define UTIL_QUEUE_TOP(name, d, flow, pipe, mutant) \
module name ( \
  input clock, input reset, \
  input enq_valid, input [7:0] enq_data, output enq_ready, \
  output deq_valid, output [7:0] deq_data, input deq_ready, \
  output [$clog2(d + 1) - 1:0] count \
); \
  util_queue #(.D(d), .FLOW(flow), .PIPE(pipe), .MUTANT(mutant)) u (.*); \
endmodule
`UTIL_QUEUE_TOP(util_queue_1, 1, 0, 0, 0)
`UTIL_QUEUE_TOP(util_queue_2, 2, 0, 0, 0)
`UTIL_QUEUE_TOP(util_queue_8, 8, 0, 0, 0)
`UTIL_QUEUE_TOP(util_queue_flow, 2, 1, 0, 0)
`UTIL_QUEUE_TOP(util_queue_pipe, 1, 0, 1, 0)
`UTIL_QUEUE_TOP(util_queue_flow_pipe, 1, 1, 1, 0)
`UTIL_QUEUE_TOP(util_queue_1_mutant, 1, 0, 0, 1)
`UTIL_QUEUE_TOP(util_queue_2_mutant, 2, 0, 0, 1)
`UTIL_QUEUE_TOP(util_queue_8_mutant, 8, 0, 0, 1)
`UTIL_QUEUE_TOP(util_queue_flow_mutant, 2, 1, 0, 2)
`UTIL_QUEUE_TOP(util_queue_pipe_mutant, 1, 0, 1, 3)
`UTIL_QUEUE_TOP(util_queue_flow_pipe_mutant, 1, 1, 1, 3)
