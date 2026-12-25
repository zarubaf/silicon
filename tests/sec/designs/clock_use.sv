// Designs for the pairs `clock_output_*` and `clock_child_data*`. Each one
// is written for this repository. The register `r` loads `d`, and it has a
// synchronous reset.

// The output `q` shows the clock.
module clock_out(input clock, input reset, input d, output q, output p);
  reg r;
  always @(posedge clock) r <= reset ? 1'b0 : d;
  assign q = clock;
  assign p = r;
endmodule

// The output `q` is 0.
module clock_zero(input clock, input reset, input d, output q, output p);
  reg r;
  always @(posedge clock) r <= reset ? 1'b0 : d;
  assign q = 1'b0;
  assign p = r;
endmodule

// A module that passes its input on.
module clock_pass(input i, output o);
  assign o = i;
endmodule

// The output `q` shows the clock through `clock_pass`.
module clock_out_through(input clock, input reset, input d, output q, output p);
  reg r;
  always @(posedge clock) r <= reset ? 1'b0 : d;
  clock_pass u (.i(clock), .o(q));
  assign p = r;
endmodule

// A child that shows its pin `d` or its register.
module clock_leaf(input clock, input d, input e, output q);
  reg h;
  always @(posedge clock) h <= e;
  assign q = d | h;
endmodule

// The parent gives the child the clock at its data pin `d`.
module clock_parent(input clock, input reset, input d, output q, output p);
  reg r;
  always @(posedge clock) r <= reset ? 1'b0 : d;
  clock_leaf u (.clock(clock), .d(clock), .e(d), .q(q));
  assign p = r;
endmodule

// The parent gives the child 0 at its data pin `d`.
module clock_parent_zero(input clock, input reset, input d, output q, output p);
  reg r;
  always @(posedge clock) r <= reset ? 1'b0 : d;
  clock_leaf u (.clock(clock), .d(1'b0), .e(d), .q(q));
  assign p = r;
endmodule
