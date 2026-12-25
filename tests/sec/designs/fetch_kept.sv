// A memory of 2**A words of W bits, with a registered read address and no read enable.
module store #(parameter A = 2, parameter W = 4) (input clock, input we, input [A-1:0] wa, input [W-1:0] wd, input [A-1:0] ra, output [W-1:0] rd);
  reg [W-1:0] m [0:(1<<A)-1];
  reg [A-1:0] ra_q;
  always @(posedge clock) if (we) m[wa] <= wd;
  always @(posedge clock) ra_q <= ra;
  assign rd = m[ra_q];
endmodule
// A parent that shows the read data only after a read, with the read address 0 when it does not read.
module fetch(input clock, input reset, input ren, input [1:0] a, input we, input [1:0] wa, input [3:0] wd, output [3:0] rdata);
  reg rv;
  wire [3:0] rd;
  store mem (.clock(clock), .we(we), .wa(wa), .wd(wd), .ra(ren ? a : 2'd0), .rd(rd));
  always @(posedge clock) rv <= ren;
  assign rdata = rv ? rd : 4'd0;
endmodule
