// A child with no body: nothing drives its output.
module leaf(input clock, input i, output o);
endmodule
module boxed(input clock, input reset, input a, output y);
  leaf u (.clock(clock), .i(a), .o(y));
endmodule
