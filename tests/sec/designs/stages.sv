// A pipeline of three stages. Only the valid bits have a reset, and a stage
// takes its data only when the stage before it is valid.
module stages(
  input clock, input reset, input in_valid, input [7:0] in_data, input [7:0] key,
  output out_valid, output [7:0] out_data
);
  reg v1, v2, v3;
  reg [7:0] d1, d2, d3;
  always_ff @(posedge clock) begin
    v1 <= reset ? 1'b0 : in_valid;
    v2 <= reset ? 1'b0 : v1;
    v3 <= reset ? 1'b0 : v2;
    if (in_valid) d1 <= in_data;
    if (v1) d2 <= d1 + key;
    if (v2) d3 <= {d2[3:0], d2[7:4]} ^ key;
  end
  assign out_valid = v3;
  assign out_data = v3 ? d3 : 8'h00;
endmodule
