// A memory of 2**A words of W bits, with a registered read address and no read enable.
module store #(parameter A = 2, parameter W = 4) (input clock, input we, input [A-1:0] wa, input [W-1:0] wd, input [A-1:0] ra, output [W-1:0] rd);
  reg [W-1:0] m [0:(1<<A)-1];
  reg [A-1:0] ra_q;
  always @(posedge clock) if (we) m[wa] <= wd;
  always @(posedge clock) ra_q <= ra;
  assign rd = m[ra_q];
endmodule
// The queue of `fifo.sv` with a memory of 9 bits for each word.
module fifo(input clock, input reset, input push, input [7:0] din, input pop, output [7:0] dout, output empty, output full);
  reg [9:0] wp, rp;
  reg [10:0] n;
  wire put = push & ~n[10];
  wire take = pop & (n != 11'd0);
  wire [9:0] head = take ? rp + 10'd1 : rp;
  wire [8:0] wide;
  store #(.A(10), .W(9)) mem (.clock(clock), .we(put), .wa(wp), .wd({1'b0, din}), .ra(head), .rd(wide));
  assign dout = wide[7:0];
  always @(posedge clock) wp <= reset ? 10'd0 : wp + {9'd0, put};
  always @(posedge clock) rp <= reset ? 10'd0 : head;
  always @(posedge clock) n <= reset ? 11'd0 : n + {10'd0, put} - {10'd0, take};
  assign empty = n == 11'd0;
  assign full = n[10];
endmodule
