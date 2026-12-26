// A memory with two write ports: the port `b` wins on one address.
module ports(input clock, input reset, input [1:0] ra, input [1:0] aa, input [1:0] ab, input [3:0] da, input [3:0] db, input ea, input eb, output [3:0] q);
  reg [3:0] word [0:3];
  always @(posedge clock) begin : put
    if (ea) word[aa] <= da;
    if (eb) word[ab] <= db;
  end
  assign q = word[ra];
endmodule
