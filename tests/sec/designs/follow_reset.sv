// `follow.sv` with another update in a reset cycle: `r` follows `~d` then.
module follow_reset(input clock, input reset, input d, output q);
  reg r;
  always @(posedge clock) r <= reset ? ~d : d;
  assign q = r;
endmodule
