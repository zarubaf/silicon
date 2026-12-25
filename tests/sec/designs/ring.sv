// Two registers that hold one token. The reset puts it into `a`, and `en`
// moves it to the other register. Thus `{a, b}` is 2'b10 or 2'b01 in each
// cycle after cycle 0, and the reachable states never have both bits at 1.
// The modules differ only in the output, which is 0 in a reset cycle.
module ring_zero(input clock, input reset, input en, output q);
  reg a, b;
  always_ff @(posedge clock)
    if (reset) {a, b} <= 2'b10;
    else if (en) {a, b} <= {b, a};
  assign q = 1'b0;
endmodule

// `q` is 1 only when both bits are 1: never, after cycle 0.
module ring_both(input clock, input reset, input en, output q);
  reg a, b;
  always_ff @(posedge clock)
    if (reset) {a, b} <= 2'b10;
    else if (en) {a, b} <= {b, a};
  assign q = ~reset & a & b;
endmodule

// `q` is 1 when the token is in `b`: in cycle 2 after an `en` in cycle 1.
module ring_second(input clock, input reset, input en, output q);
  reg a, b;
  always_ff @(posedge clock)
    if (reset) {a, b} <= 2'b10;
    else if (en) {a, b} <= {b, a};
  assign q = ~reset & ~a & b;
endmodule
