// SPDX-License-Identifier: Apache-2.0
//! The random stimulus of a pair: the clocks, the reset, and the inputs of
//! each step, and the start values. One seed gives all of them, so a run is
//! reproducible from its seed.

use std::fmt::Write as _;

/// A random generator: `splitmix64`.
pub struct Random(u64);

impl Random {
    pub fn new(seed: u64) -> Random {
        Random(seed)
    }

    pub fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        z ^ (z >> 31)
    }

    /// Whether an event with the chance `part` in `whole` comes.
    pub fn chance(&mut self, part: u64, whole: u64) -> bool {
        self.next() % whole < part
    }

    /// A random value of `width` bits in hexadecimal digits, the high digit
    /// first.
    pub fn hex(&mut self, width: usize) -> String {
        let digits = width.div_ceil(4);
        let mut text = String::with_capacity(digits);
        let mut word = 0;
        for index in 0..digits {
            if index % 16 == 0 {
                word = self.next();
            }
            let mut digit = word & 0xf;
            word >>= 4;
            // The high digit holds only the bits of the width.
            if index == 0 && !width.is_multiple_of(4) {
                digit &= (1 << (width % 4)) - 1;
            }
            let _ = write!(text, "{digit:x}");
        }
        text
    }
}

/// The complement of the hexadecimal value `hex`, digit for digit.
pub fn complement(hex: &str) -> String {
    let flip = |c: char| c.to_digit(16).and_then(|d| char::from_digit(15 - d, 16));
    hex.chars().map(|c| flip(c).unwrap_or(c)).collect()
}

/// The chances, in 64ths, that an input keeps its value in a step. Each
/// input gets one of them for each seed, so some inputs stay stable for runs
/// of steps.
const HOLDS: [u64; 4] = [0, 32, 56, 63];

/// What a schedule needs to know of a pair.
pub struct Plan<'a> {
    /// The number of clocks.
    pub clocks: usize,
    /// Whether the pair has a reset.
    pub reset: bool,
    /// The width of each data input, in the order of the stimulus.
    pub inputs: &'a [usize],
    pub steps: usize,
    /// The chance in percent of an active reset in a step after cycle 0.
    pub reset_percent: u64,
}

/// The values of each step. A step first sets the clocks, so a rising edge
/// takes the reset and the inputs of the step before. Then it sets the reset
/// and the inputs.
pub struct Schedule {
    pub clocks: Vec<Vec<bool>>,
    /// Whether the reset is active.
    pub reset: Vec<bool>,
    pub inputs: Vec<Vec<String>>,
    /// The number of rising edges of the first clock up to each step. Cycle
    /// 0 is each step before the first one.
    pub cycle: Vec<usize>,
}

/// The schedule of `plan` from `random`. With one clock, the clock is 0 in
/// each even step and 1 in each odd step. With more clocks, each clock is 0
/// in step 0 and changes with the chance 1/2 in each later step, so the two
/// clocks have no relation (the design of the Chipyard equivalence, section
/// 4.10). The reset is active in cycle 0, and later with the chance of the
/// plan.
pub fn schedule(plan: &Plan, random: &mut Random) -> Schedule {
    let holds: Vec<u64> = plan
        .inputs
        .iter()
        .map(|_| HOLDS[usize::try_from(random.next() % 4).unwrap_or(0)])
        .collect();
    let mut schedule = Schedule {
        clocks: Vec::new(),
        reset: Vec::new(),
        inputs: Vec::new(),
        cycle: Vec::new(),
    };
    let mut clocks = vec![false; plan.clocks];
    let mut inputs: Vec<String> = Vec::new();
    let mut cycle = 0;
    for step in 0..plan.steps {
        let before = clocks.first().copied().unwrap_or(false);
        if plan.clocks == 1 {
            clocks[0] = step % 2 == 1;
        } else if step > 0 {
            for clock in &mut clocks {
                *clock ^= random.chance(1, 2);
            }
        }
        cycle += usize::from(!before && clocks.first().copied().unwrap_or(false));
        let reset = plan.reset && (cycle == 0 || random.chance(plan.reset_percent, 100));
        inputs = plan
            .inputs
            .iter()
            .zip(&holds)
            .enumerate()
            .map(|(index, (width, hold))| match inputs.get(index) {
                Some(old) if random.chance(*hold, 64) => old.clone(),
                _ => random.hex(*width),
            })
            .collect();
        schedule.clocks.push(clocks.clone());
        schedule.reset.push(reset);
        schedule.inputs.push(inputs.clone());
        schedule.cycle.push(cycle);
    }
    schedule
}

/// The stimulus file of one side: the start values `starts`, and the first
/// `steps` steps of `schedule`. `active` is the active value of the reset of
/// the side, or `None` for a side with no reset.
pub fn text(starts: &[String], schedule: &Schedule, steps: usize, active: Option<bool>) -> String {
    let mut text = String::new();
    for start in starts {
        let _ = writeln!(text, "{start}");
    }
    let _ = writeln!(text, "{steps}");
    for step in 0..steps.min(schedule.clocks.len()) {
        let clocks: Vec<&str> = schedule.clocks[step]
            .iter()
            .map(|c| if *c { "1" } else { "0" })
            .collect();
        let mut words = clocks.join(" ");
        if let Some(active) = active {
            let _ = write!(words, " {}", u8::from(schedule.reset[step] == active));
        }
        for input in &schedule.inputs[step] {
            let _ = write!(words, " {input}");
        }
        let _ = writeln!(text, "{words}");
    }
    text
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_random_value_has_the_digits_of_its_width() {
        let mut random = Random::new(1);
        for width in [1, 3, 4, 5, 64, 65, 100] {
            let hex = random.hex(width);
            assert_eq!(hex.len(), width.div_ceil(4));
            let high = u8::from_str_radix(&hex[..1], 16).unwrap();
            assert!(
                u32::from(high) < 1 << (width - 4 * (hex.len() - 1)),
                "{width}"
            );
        }
        assert_eq!(complement("0f3a"), "f0c5");
        let [mut a, mut b] = [Random::new(7), Random::new(7)];
        assert_eq!(a.hex(200), b.hex(200));
    }

    #[test]
    fn one_clock_rises_in_each_odd_step_and_the_reset_holds_in_cycle_0() {
        let plan = Plan {
            clocks: 1,
            reset: true,
            inputs: &[4, 1],
            steps: 6,
            reset_percent: 0,
        };
        let schedule = schedule(&plan, &mut Random::new(3));
        let clocks: Vec<bool> = schedule.clocks.iter().map(|c| c[0]).collect();
        assert_eq!(clocks, [false, true, false, true, false, true]);
        assert_eq!(schedule.cycle, [0, 1, 1, 2, 2, 3]);
        assert_eq!(schedule.reset, [true, false, false, false, false, false]);
        let text = text(&["ab".to_owned()], &schedule, 2, Some(false));
        let lines: Vec<&str> = text.lines().collect();
        assert_eq!(lines[..2], ["ab", "2"]);
        // An active reset of 0 is 0 in cycle 0.
        assert!(lines[2].starts_with("0 0 "), "{text}");
        assert!(lines[3].starts_with("1 1 "), "{text}");
        let bare = super::text(&[], &schedule, 1, None);
        assert_eq!(bare.lines().nth(1).unwrap().split(' ').count(), 3, "{bare}");
        assert_eq!(lines.len(), 4);
    }

    #[test]
    fn more_clocks_keep_the_reset_until_the_first_clock_rises() {
        let plan = Plan {
            clocks: 2,
            reset: true,
            inputs: &[],
            steps: 200,
            reset_percent: 0,
        };
        let schedule = schedule(&plan, &mut Random::new(5));
        assert_eq!(schedule.clocks[0], [false, false]);
        let first = schedule.cycle.iter().position(|c| *c == 1).unwrap();
        assert!(schedule.reset[..first].iter().all(|r| *r));
        assert!(schedule.reset[first..].iter().all(|r| !*r));
        // The second clock changes in some step in which the first one does not.
        let alone = (1..200).any(|s| {
            let [a, b] = [&schedule.clocks[s - 1], &schedule.clocks[s]];
            a[0] == b[0] && a[1] != b[1]
        });
        assert!(alone);
    }
}
