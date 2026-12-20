// SPDX-License-Identifier: Apache-2.0
//! The edge gate of spec section 8.1. `--externalize-registers` takes a
//! single clock port, and it drops the clock of each register. The gate
//! makes each clock port of the top an edge bit, clocks each register with
//! one new port, and puts the edge bit into the next value of the register.

#[cfg(test)]
mod tests {
    use super::*;

    /// The output of `circt-opt` with the ports `ports` and the body `body`
    /// in the module `top`, and a module `sub` that the gate leaves alone.
    fn module(ports: &str, body: &str) -> String {
        format!(
            "module {{\n  hw.module @sub(in %clk : !seq.clock) {{\n    hw.output\n  }}\n  \
             hw.module @top({ports}) {{\n{body}  }}\n}}\n"
        )
    }

    const PORTS: &str = "in %clk : !seq.clock, in %rst : i1, in %a : i4, out q : i4";
    const GATED: &str =
        "in %clk$$lec : !seq.clock, in %clk : i1, in %rst : i1, in %a : i4, out q : i4";

    fn gated(body: &str) -> String {
        gate(&module(PORTS, body), "top").unwrap()
    }

    fn refused(body: &str) -> String {
        format!("{:#}", gate(&module(PORTS, body), "top").unwrap_err())
    }

    #[test]
    fn a_compreg_takes_the_edge_bit() {
        let body = "    %0 = comb.add %reg$$r, %a : i4\n    \
                    %reg$$r = seq.compreg %0, %clk : i4  \n    \
                    hw.output %reg$$r : i4\n";
        assert_eq!(
            gated(body),
            module(
                GATED,
                "    %0 = comb.add %reg$$r, %a : i4\n    \
                 %1 = comb.mux %clk, %0, %reg$$r : i4\n    \
                 %reg$$r = seq.compreg %1, %clk$$lec : i4\n    \
                 hw.output %reg$$r : i4\n"
            )
        );
    }

    #[test]
    fn a_compreg_with_a_reset_takes_the_reset_inside_the_edge() {
        let body = "    %c3_i4 = hw.constant 3 : i4\n    \
                    %reg$$s = seq.compreg %a, %clk reset %rst, %c3_i4 : i4  \n    \
                    hw.output %reg$$s : i4\n";
        assert_eq!(
            gated(body),
            module(
                GATED,
                "    %c3_i4 = hw.constant 3 : i4\n    \
                 %0 = comb.mux %rst, %c3_i4, %a : i4\n    \
                 %1 = comb.mux %clk, %0, %reg$$s : i4\n    \
                 %reg$$s = seq.compreg %1, %clk$$lec : i4\n    \
                 hw.output %reg$$s : i4\n"
            )
        );
    }

    #[test]
    fn a_compreg_keeps_its_name() {
        let body = "    %m2Freg$$mem = seq.compreg name \"m/reg$$mem\" %a, %clk : i4  \n    \
                    hw.output %m2Freg$$mem : i4\n";
        assert_eq!(
            gated(body),
            module(
                GATED,
                "    %0 = comb.mux %clk, %a, %m2Freg$$mem : i4\n    \
                 %m2Freg$$mem = seq.compreg name \"m/reg$$mem\" %0, %clk$$lec : i4\n    \
                 hw.output %m2Freg$$mem : i4\n"
            )
        );
    }

    #[test]
    fn a_firreg_becomes_a_compreg() {
        let body = "    %r = seq.firreg %a clock %clk : i4\n    hw.output %r : i4\n";
        assert_eq!(
            gated(body),
            module(
                GATED,
                "    %0 = comb.mux %clk, %a, %r : i4\n    \
                 %r = seq.compreg %0, %clk$$lec : i4\n    \
                 hw.output %r : i4\n"
            )
        );
    }

    #[test]
    fn a_firreg_keeps_its_name() {
        let body = "    %u2Freg$$b$$a = seq.firreg %a clock %clk {name = \"u/reg$$b$$a\"} : i4\n    \
                    hw.output %u2Freg$$b$$a : i4\n";
        assert_eq!(
            gated(body),
            module(
                GATED,
                "    %0 = comb.mux %clk, %a, %u2Freg$$b$$a : i4\n    \
                 %u2Freg$$b$$a = seq.compreg name \"u/reg$$b$$a\" %0, %clk$$lec : i4\n    \
                 hw.output %u2Freg$$b$$a : i4\n"
            )
        );
    }

    #[test]
    fn a_fresh_value_follows_the_highest_number() {
        let body = "    %7 = comb.add %r, %a : i4\n    \
                    %r = seq.firreg %7 clock %clk : i4\n    hw.output %r : i4\n";
        assert_eq!(
            gated(body),
            module(
                GATED,
                "    %7 = comb.add %r, %a : i4\n    \
                 %8 = comb.mux %clk, %7, %r : i4\n    \
                 %r = seq.compreg %8, %clk$$lec : i4\n    \
                 hw.output %r : i4\n"
            )
        );
    }

    /// The mismatch of #296: one side has no register, so its clock port
    /// stays an `i1` after `--prepare-for-bmc`.
    #[test]
    fn a_clock_port_without_a_register_becomes_an_edge_bit() {
        let body = "    hw.output %a : i4\n";
        assert_eq!(
            gated(body),
            module("in %clk : i1, in %rst : i1, in %a : i4, out q : i4", body)
        );
    }

    #[test]
    fn a_top_without_a_clock_port_stays_the_same() {
        let text = module("in %a : i4, out q : i4", "    hw.output %a : i4\n");
        assert_eq!(gate(&text, "top").unwrap(), text);
    }

    #[test]
    fn a_top_with_two_clock_ports_is_refused() {
        let text = module(
            "in %clk_a : !seq.clock, in %clk_b : !seq.clock",
            "    hw.output\n",
        );
        assert_eq!(
            format!("{:#}", gate(&text, "top").unwrap_err()),
            "the top `top` has 2 clock ports, and the edge gate takes a single clock until \
             phase 7 (#553)"
        );
    }

    #[test]
    fn an_inverted_clock_is_refused() {
        let error = refused(
            "    %0 = seq.clock_inv %clk\n    \
             %rn = seq.firreg %a clock %0 : i4\n    hw.output %rn : i4\n",
        );
        assert_eq!(
            error,
            "the edge gate cannot take `%rn = seq.firreg %a clock %0 : i4`: its clock `%0` \
             comes from `seq.clock_inv`, not from a clock port of the top `top`"
        );
    }

    #[test]
    fn a_clock_made_from_logic_is_refused() {
        let error = refused(
            "    %0 = seq.from_clock %clk\n    %1 = comb.xor %0, %rst : i1\n    \
             %2 = seq.to_clock %1\n    \
             %reg$$r = seq.compreg %a, %2 : i4\n    hw.output %reg$$r : i4\n",
        );
        assert_eq!(
            error,
            "the edge gate cannot take `%reg$$r = seq.compreg %a, %2 : i4`: its clock `%2` \
             comes from `seq.to_clock`, not from a clock port of the top `top`"
        );
    }

    #[test]
    fn an_asynchronous_reset_is_refused() {
        let error = refused(
            "    %c3_i4 = hw.constant 3 : i4\n    \
             %ra = seq.firreg %a clock %clk reset async %rst, %c3_i4 : i4\n    \
             hw.output %ra : i4\n",
        );
        assert_eq!(
            error,
            "the edge gate cannot take `%ra = seq.firreg %a clock %clk reset async %rst, \
             %c3_i4 : i4`: an asynchronous reset"
        );
    }

    #[test]
    fn a_reset_operand_of_a_firreg_is_refused() {
        let error = refused(
            "    %c3_i4 = hw.constant 3 : i4\n    \
             %rs = seq.firreg %a clock %clk reset sync %rst, %c3_i4 : i4\n    \
             hw.output %rs : i4\n",
        );
        assert_eq!(
            error,
            "the edge gate cannot take `%rs = seq.firreg %a clock %clk reset sync %rst, \
             %c3_i4 : i4`: a reset operand of a `seq.firreg`"
        );
    }

    #[test]
    fn another_operand_of_a_compreg_is_refused() {
        let error = refused(
            "    %reg$$r = seq.compreg %a, %clk initial %rst : i4\n    hw.output %reg$$r : i4\n",
        );
        assert_eq!(
            error,
            "the edge gate cannot take `%reg$$r = seq.compreg %a, %clk initial %rst : i4`: \
             the operand `initial`"
        );
    }

    #[test]
    fn a_preset_is_refused() {
        let error =
            refused("    %rp = seq.firreg %a clock %clk preset 3 : i4\n    hw.output %rp : i4\n");
        assert_eq!(
            error,
            "the edge gate cannot take `%rp = seq.firreg %a clock %clk preset 3 : i4`: \
             a preset"
        );
    }

    #[test]
    fn a_register_with_a_clock_enable_is_refused() {
        let error = refused(
            "    %reg$$r = seq.compreg.ce %a, %clk, %rst : i4\n    hw.output %reg$$r : i4\n",
        );
        assert_eq!(
            error,
            "the edge gate cannot take `%reg$$r = seq.compreg.ce %a, %clk, %rst : i4`: \
             `seq.compreg.ce` holds state, and the gate takes only `seq.compreg` and \
             `seq.firreg`"
        );
    }

    #[test]
    fn another_operation_that_holds_state_is_refused() {
        let error = refused(
            "    %m = seq.firmem 0, 1, undefined, undefined : <4 x 4>\n    \
             hw.output %a : i4\n",
        );
        assert_eq!(
            error,
            "the edge gate cannot take `%m = seq.firmem 0, 1, undefined, undefined : <4 x 4>`: \
             `seq.firmem` holds state, and the gate takes only `seq.compreg` and `seq.firreg`"
        );
    }

    #[test]
    fn another_user_of_a_clock_port_is_refused() {
        let error = refused(
            "    %0 = seq.from_clock %clk\n    %1 = comb.concat %0, %0, %0, %0 : i1, i1, i1, i1\n    \
             hw.output %1 : i4\n",
        );
        assert_eq!(
            error,
            "the edge gate cannot take `%0 = seq.from_clock %clk`: it uses the clock port \
             `%clk`, and only the clock of a register may"
        );
    }

    #[test]
    fn a_clock_port_as_a_next_value_is_refused() {
        let error =
            refused("    %r = seq.firreg %clk clock %clk : !seq.clock\n    hw.output %a : i4\n");
        assert_eq!(
            error,
            "the edge gate cannot take `%r = seq.firreg %clk clock %clk : !seq.clock`: it uses \
             the clock port `%clk`, and only the clock of a register may"
        );
    }
}
