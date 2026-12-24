// A reset of `st` to 5 in each cycle with the reset at 1, in a `case`
// statement. The constant propagation of Yosys does not see it.
module hidden_case(input clock, input reset, input en, input [3:0] d, output [3:0] q);
  reg [3:0] st;
  always @(posedge clock)
    case ({reset, en})
      2'b10, 2'b11: st <= 4'd5;
      2'b01: st <= d;
      default: ;
    endcase
  assign q = st;
endmodule
