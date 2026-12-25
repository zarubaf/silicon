// A child with the attribute `blackbox`: Yosys drops its body, so the text keeps only the pins.
(* blackbox *)
module leaf(input clock, input i, output o);
  assign o = i;
endmodule
module boxed(input clock, input reset, input a, output y);
  leaf u (.clock(clock), .i(a), .o(y));
endmodule
