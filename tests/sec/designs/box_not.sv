// The black box of `box.sv` with another body: the child inverts its input.
(* blackbox *)
module leaf(input clock, input i, output o);
  assign o = ~i;
endmodule
module boxed(input clock, input reset, input a, output y);
  leaf u (.clock(clock), .i(a), .o(y));
endmodule
