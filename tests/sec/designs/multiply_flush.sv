// The multiplier of `multiply.sv` with a register that the reset sets. It clears the
// product one cycle after the reset, so the reset reaches the product only through it.
module multiply(
  input clock, input reset, input req_valid, input [7:0] req_a, input [7:0] req_b,
  output req_ready, output resp_valid, output [15:0] resp_data
);
  // The state: 0 is idle, 1 is busy, and 2 is done. Only the state has a reset.
  reg [1:0] state;
  reg [15:0] product, multiplicand;
  reg [7:0] multiplier;
  reg [2:0] count;
  reg flush;
  always @(posedge clock) begin
    if (reset) state <= 2'd0;
    else if (state == 2'd0 && req_valid) state <= 2'd1;
    else if (state == 2'd1 && count == 3'd7) state <= 2'd2;
    else if (state == 2'd2) state <= 2'd0;
    if (state == 2'd0 && req_valid) begin
      product <= 16'd0;
      multiplicand <= {8'd0, req_a};
      multiplier <= req_b;
      count <= 3'd0;
    end else if (state == 2'd1) begin
      if (multiplier[0]) product <= product + multiplicand;
      multiplicand <= multiplicand << 1;
      multiplier <= multiplier >> 1;
      count <= count + 3'd1;
    end
    flush <= reset;
    if (flush) product <= 16'hFFFF;
  end
  assign req_ready = state == 2'd0;
  assign resp_valid = state == 2'd2;
  assign resp_data = resp_valid ? product : 16'd0;
endmodule
