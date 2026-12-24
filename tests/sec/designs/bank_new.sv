// `bank_late.sv` with the new data for a read of the address of a write.
module bank(input clock, input reset, input [1:0] ra, input [1:0] wa, input [3:0] d, input we, output [3:0] q);
  reg [3:0] slot [0:3];
  reg [3:0] out;
  always @(posedge clock) begin : update
    if (we) slot[wa] <= d;
    out <= we && wa == ra ? d : slot[ra];
  end
  assign q = out;
endmodule
