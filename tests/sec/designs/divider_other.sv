// `divider.sv` in another structure, with the same registers and the same
// next value of each register in each state: the subtraction adds the
// complement, the state is a `case` statement, and the selections are
// masks.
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
  wire [32:0] diff = shifted + {1'b1, ~divisor} + 33'd1;
  wire fits = ~diff[32];
  wire start = req_ready & req_valid;
  wire busy = state == 2'd1;
  always_ff @(posedge clock) begin
    case (state)
      2'd0: state <= req_valid ? 2'd1 : 2'd0;
      2'd1: state <= &count[4:0] & ~count[5] ? 2'd2 : 2'd1;
      2'd2: state <= 2'd0;
      default: state <= state;
    endcase
    if (reset) state <= 2'd0;
  end
  always_ff @(posedge clock) begin
    quot <= start ? req_a : busy ? {quot[30:0], fits} : quot;
    rem <= start ? 33'd0 : busy ? ({33{fits}} & diff | {33{~fits}} & shifted) : rem;
    divisor <= start ? req_b : divisor;
    count <= start ? 6'd0 : busy ? count - 6'd63 : count;
  end
  assign req_ready = ~|state;
  assign resp_valid = state[1] & ~state[0];
  assign resp_quot = {32{resp_valid}} & quot;
  assign resp_rem = {32{resp_valid}} & rem[31:0];
endmodule
