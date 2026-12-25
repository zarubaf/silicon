// `divider.sv` with a mutant of the state: it leaves the busy state one
// cycle early.
module divider(
  input clock, input reset, input req_valid, input [31:0] req_a, input [31:0] req_b,
  output req_ready, output resp_valid, output [31:0] resp_quot, output [31:0] resp_rem
);
  reg [1:0] state;
  reg [5:0] count;
  reg [31:0] quot;
  reg [32:0] rem;
  reg [31:0] divisor;
  wire [32:0] shifted = {rem[31:0], quot[31]};
  wire [32:0] diff = shifted - {1'b0, divisor};
  wire fits = !diff[32];
  always_ff @(posedge clock) begin
    if (reset) state <= 2'd0;
    else if (state == 2'd0 && req_valid) state <= 2'd1;
    else if (state == 2'd1 && count == 6'd30) state <= 2'd2;
    else if (state == 2'd2) state <= 2'd0;
    if (state == 2'd0 && req_valid) begin
      quot <= req_a;
      rem <= 33'd0;
      divisor <= req_b;
      count <= 6'd0;
    end else if (state == 2'd1) begin
      rem <= fits ? diff : shifted;
      quot <= {quot[30:0], fits};
      count <= count + 6'd1;
    end
  end
  assign req_ready = state == 2'd0;
  assign resp_valid = state == 2'd2;
  assign resp_quot = resp_valid ? quot : 32'd0;
  assign resp_rem = resp_valid ? rem[31:0] : 32'd0;
endmodule
