// `trio.sv` with registers, but a write to the address 3 sets `w2`.
module trio(input clock, input reset, input [1:0] ra, input [1:0] wa, input [3:0] d, input we, output [3:0] q);
  reg [3:0] w0, w1, w2;
  always @(posedge clock) begin : update
    if (we && wa == 2'd0) w0 <= d;
    if (we && wa == 2'd1) w1 <= d;
    if (we && wa[1]) w2 <= d;
  end
  assign q = ra[1] ? (ra[0] ? 4'd0 : w2) : (ra[0] ? w1 : w0);
endmodule
