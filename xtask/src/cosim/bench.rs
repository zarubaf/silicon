// SPDX-License-Identifier: Apache-2.0
//! The testbench of one side of a pair, and what Verilator tells about the
//! side: the ports from the header of its C++ model (`--cc`), and the state
//! of an instance from the reset of each variable in that model.

use std::collections::BTreeMap;
use std::fmt::Write as _;
use std::path::Path;

use anyhow::Result;
use regex::Regex;

/// The name of the top module of the testbench.
pub const NAME: &str = "cosim_bench";

/// A port of a side: its name, its width, and whether it is an input.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Port {
    pub name: String,
    pub width: usize,
    pub input: bool,
}

/// A variable that Verilator keeps: its path below the top, its width, and
/// the number of its words for each unpacked dimension, the first
/// dimension first.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Variable {
    pub path: String,
    pub width: usize,
    pub words: Vec<usize>,
}

impl Variable {
    /// The number of values of the variable.
    pub fn count(&self) -> usize {
        self.words.iter().product()
    }
}

/// The text of the name `name` that Verilator wrote into C++: each `__0XY`
/// is the character with the code `XY`, and `__BRA__` and `__KET__` are
/// brackets.
fn decode(name: &str) -> String {
    let name = name.replace("__BRA__", "[").replace("__KET__", "]");
    let mut text = String::new();
    let mut rest = name.as_str();
    while let Some(at) = rest.find("__0") {
        let code = rest
            .get(at + 3..at + 5)
            .and_then(|c| u8::from_str_radix(c, 16).ok());
        let (end, shown) = match code {
            Some(code) => (at + 5, char::from(code).to_string()),
            None => (at + 3, "__0".to_owned()),
        };
        text.push_str(&rest[..at]);
        text.push_str(&shown);
        rest = &rest[end..];
    }
    text + rest
}

/// The ports of the header `header` of a model of Verilator.
pub fn ports(header: &str) -> Result<Vec<Port>> {
    let pattern = Regex::new(r"VL_(IN|OUT|INOUT)(?:8|16|64|W)?\(&(\w+),(\d+),(\d+)")?;
    let mut ports = Vec::new();
    for found in pattern.captures_iter(header) {
        let (high, low): (usize, usize) = (found[3].parse()?, found[4].parse()?);
        anyhow::ensure!(&found[1] != "INOUT", "the port `{}` is an inout", &found[2]);
        ports.push(Port {
            name: decode(&found[2]),
            width: high - low + 1,
            input: &found[1] == "IN",
        });
    }
    Ok(ports)
}

/// The variables below the top that the C++ code `code` of a flat model
/// resets with a random value (`--x-initial unique`). A name of Verilator,
/// which starts with `__V`, is not a variable of the text.
pub fn variables(code: &str) -> Result<Vec<Variable>> {
    let bound = Regex::new(r"for \(int __Vi\d+ = 0; __Vi\d+ < (\d+);")?;
    let reset = Regex::new(r"RAND_RESET_[A-Z]\((\d+),")?;
    let name = Regex::new(r"vlSelf->(\w+)")?;
    let mut loops = Vec::new();
    let mut found = Vec::new();
    for line in code.lines() {
        if let Some(words) = bound.captures(line) {
            loops.push(words[1].parse()?);
            continue;
        }
        if line.trim() == "}" {
            loops.pop();
            continue;
        }
        let (Some(width), Some(var)) = (reset.captures(line), name.captures(line)) else {
            continue;
        };
        let parts: Vec<&str> = var[1].split("__DOT__").collect();
        let Some((_, below)) = parts.split_first() else {
            continue;
        };
        if below.is_empty() || below.iter().any(|p| p.starts_with("__V")) {
            continue;
        }
        let path: Vec<String> = below.iter().map(|p| decode(p)).collect();
        found.push(Variable {
            path: path.join("."),
            width: width[1].parse()?,
            words: loops.clone(),
        });
    }
    Ok(found)
}

/// The variables of the C++ files whose names end with `Slow.cpp` in the
/// directory `dir`, in the order of the names of the files.
pub fn read_variables(dir: &Path) -> Result<Vec<Variable>> {
    let mut files: Vec<_> = std::fs::read_dir(dir)?
        .filter_map(|entry| Some(entry.ok()?.path()))
        .filter(|path| path.to_string_lossy().ends_with("Slow.cpp"))
        .collect();
    files.sort();
    let mut found = Vec::new();
    for file in files {
        found.extend(variables(&std::fs::read_to_string(&file)?)?);
    }
    Ok(found)
}

/// The Verilog text of the path `path` below the instance `dut`. Each
/// name is an escaped identifier, so a keyword or a `$` needs no case of its
/// own. An index in brackets stays after its name.
pub fn reference(path: &str) -> String {
    let mut text = "dut".to_owned();
    for part in path.split('.') {
        let (name, index) = part.find('[').map_or((part, ""), |at| part.split_at(at));
        let _ = write!(text, ".\\{name} {index}");
    }
    text
}

/// The escaped identifier of the name `name`.
fn escaped(name: &str) -> String {
    format!("\\{name} ")
}

/// One start value of the testbench: the text of the targets of a map line,
/// or one variable of a child. The testbench reads each value twice: first
/// its complement, and then the value. The value `dK` of the deposit `K` has
/// the width of its targets, and the option `+widths` prints these widths.
pub enum Deposit {
    /// The targets of a line, the high bits first.
    Line(Vec<String>),
    /// A variable of a child with one value for each word. A force and a
    /// release set a variable with no words, so it can be a net.
    Variable(Variable),
}

/// What the testbench does with a port of one side (the design of the
/// Chipyard equivalence, section 4.16). An output of one side with no claim
/// stays open.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Bound {
    /// An input with this Verilog constant.
    Tie(String),
    /// An input with a random value of the seed of Verilator in each step.
    Any,
    /// An input on the clock of this index.
    Clock(usize),
    /// An output that the testbench shows after the data outputs, so the
    /// run can check its constant.
    Constant,
}

/// A port of one side: its name, its width, and what the testbench does
/// with it.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Lone {
    pub name: String,
    pub width: usize,
    pub bound: Bound,
}

/// The controls of a side: the clock inputs, and the reset input with its
/// active value.
pub struct Controls<'a> {
    pub clocks: &'a [String],
    pub reset: Option<(&'a str, bool)>,
}

/// The testbench of the top `top` with the controls `controls`, the data
/// ports `data` in the order of the stimulus, the ports of one side `solos`,
/// and the start values `deposits`. Each line of the output shows the data
/// outputs, and then the outputs of `solos` with a constant.
pub fn testbench(
    top: &str,
    controls: &Controls,
    data: &[Port],
    solos: &[Lone],
    deposits: &[Deposit],
) -> String {
    let mut text =
        format!("// The testbench of one side of `cargo xtask cosim`.\nmodule {NAME};\n");
    let mut pins = Vec::new();
    for (index, clock) in controls.clocks.iter().enumerate() {
        let _ = writeln!(text, "  logic c{index} = 1'b0;");
        pins.push(format!(".{}(c{index})", escaped(clock)));
    }
    if let Some((reset, active)) = controls.reset {
        let _ = writeln!(text, "  logic r = 1'b{};", u8::from(!active));
        pins.push(format!(".{}(r)", escaped(reset)));
    }
    for (index, port) in data.iter().enumerate() {
        let (kind, init) = if port.input {
            ("logic", " = '0")
        } else {
            ("wire", "")
        };
        let _ = writeln!(text, "  {kind} [{}:0] p{index}{init};", port.width - 1);
        pins.push(format!(".{}(p{index})", escaped(&port.name)));
    }
    let mut constants = Vec::new();
    let mut free = String::new();
    for (index, solo) in solos.iter().enumerate() {
        let name = escaped(&solo.name);
        match &solo.bound {
            Bound::Tie(value) => pins.push(format!(".{name}({value})")),
            Bound::Any => {
                let _ = writeln!(text, "  logic [{}:0] f{index};", solo.width - 1);
                pins.push(format!(".{name}(f{index})"));
                // `$urandom` gives 32 bits, and the assignment cuts the high bits.
                let words = vec!["$urandom"; solo.width.div_ceil(32)].join(", ");
                let _ = writeln!(free, "      f{index} = {{{words}}};");
            }
            Bound::Clock(clock) => pins.push(format!(".{name}(c{clock})")),
            Bound::Constant => {
                let _ = writeln!(text, "  wire [{}:0] k{index};", solo.width - 1);
                pins.push(format!(".{name}(k{index})"));
                constants.push(format!("k{index}"));
            }
        }
    }
    let _ = writeln!(text, "  {} dut ({});", escaped(top), pins.join(", "));
    let mut widths = String::new();
    for (index, deposit) in deposits.iter().enumerate() {
        let width = match deposit {
            Deposit::Line(targets) => format!("$bits({{{}}})", targets.join(", ")),
            Deposit::Variable(variable) => variable.width.to_string(),
        };
        let _ = writeln!(text, "  logic [{width}-1:0] d{index};");
        let _ = writeln!(widths, "      $display(\"w %0d\", $bits(d{index}));");
    }
    let _ = write!(
        text,
        "  integer fd, code, steps, step;\n  string stim, wave;\n  initial begin\n    \
         if ($test$plusargs(\"widths\")) begin\n{widths}      $finish;\n    end\n    \
         if (!$value$plusargs(\"stim=%s\", stim)) $fatal(1, \"no stimulus\");\n    \
         fd = $fopen(stim, \"r\");\n"
    );
    // The first pass writes the complement of each value. Thus each start value
    // is a change at time 1, the same change on both sides: an asynchronous reset
    // from a register acts where its start value is active, as in the steps of `sec`.
    for pass in ["complements", "values"] {
        let _ = writeln!(text, "    // The {pass}.");
        for (index, deposit) in deposits.iter().enumerate() {
            text.push_str(&deposit_text(index, deposit));
        }
        text.push_str("    #1;\n");
    }
    text.push_str(
        "    if ($value$plusargs(\"wave=%s\", wave)) begin\n      $dumpfile(wave);\n      \
         $dumpvars(0, dut);\n    end\n    code = $fscanf(fd, \"%d\", steps);\n    \
         for (step = 0; step < steps; step++) begin\n",
    );
    // The clocks change first, so a rising edge takes the inputs of the step before.
    for index in 0..controls.clocks.len() {
        let _ = writeln!(text, "      code = $fscanf(fd, \"%h\", c{index});");
    }
    text.push_str("      #1;\n");
    if controls.reset.is_some() {
        text.push_str("      code = $fscanf(fd, \"%h\", r);\n");
    }
    let mut shown = Vec::new();
    for (index, port) in data.iter().enumerate() {
        if port.input {
            let _ = writeln!(text, "      code = $fscanf(fd, \"%h\", p{index});");
        } else {
            shown.push(format!("p{index}"));
        }
    }
    // The other side has no such input, so the stimulus has no value of it.
    text.push_str(&free);
    shown.extend(constants);
    let format = vec!["%h"; shown.len()].join(" ");
    let _ = write!(text, "      #1;\n      $display(\"= {format}\"");
    for name in shown {
        let _ = write!(text, ", {name}");
    }
    text.push_str(");\n    end\n    $finish;\n  end\nendmodule\n");
    text
}

/// The statements of the testbench for the start value `deposit` with the
/// number `index`.
fn deposit_text(index: usize, deposit: &Deposit) -> String {
    let v = format!("d{index}");
    match deposit {
        Deposit::Line(targets) => format!(
            "    code = $fscanf(fd, \"%h\", {v});\n    {{{}}} = {v};\n",
            targets.join(", ")
        ),
        Deposit::Variable(variable) if variable.words.is_empty() => {
            let target = reference(&variable.path);
            format!(
                "    code = $fscanf(fd, \"%h\", {v});\n    force {target} = {v};\n    release {target};\n"
            )
        }
        Deposit::Variable(variable) => {
            let target = reference(&variable.path);
            let names: Vec<String> = (0..variable.words.len()).map(|i| format!("i{i}")).collect();
            let index = names.iter().fold(String::new(), |mut index, name| {
                let _ = write!(index, "[{name}]");
                index
            });
            format!(
                "    foreach ({target}[{}]) begin\n      code = $fscanf(fd, \"%h\", {v});\n      \
                 {target}{index} = {v};\n    end\n",
                names.join(", ")
            )
        }
    }
}

/// The data ports of the two sides `ports` without the controls `controls`
/// of each side, by name. A port on one side only, or with two widths or two
/// directions, is a fault.
pub fn data_ports(ports: [&[Port]; 2], controls: [&Controls; 2]) -> Result<Vec<Port>, String> {
    let mut found: [BTreeMap<&str, &Port>; 2] = Default::default();
    for side in 0..2 {
        let control = controls[side];
        let clocks = control.clocks.iter().map(String::as_str);
        let names: Vec<&str> = clocks.chain(control.reset.map(|r| r.0)).collect();
        for name in &names {
            match ports[side].iter().find(|p| p.name == *name) {
                Some(port) if port.input && port.width == 1 => {}
                Some(_) => return Err(format!("`{name}` is no input of one bit")),
                None => return Err(format!("`{name}` is no port")),
            }
        }
        for port in ports[side] {
            if !names.contains(&port.name.as_str()) {
                found[side].insert(&port.name, port);
            }
        }
    }
    let [reference, subject] = &found;
    for (name, port) in reference {
        match subject.get(name) {
            None => return Err(format!("the port `{name}` is on the reference only")),
            Some(other) if *other != *port => {
                return Err(format!("the port `{name}` differs: a width or a direction"));
            }
            Some(_) => {}
        }
    }
    if let Some(name) = subject.keys().find(|n| !reference.contains_key(*n)) {
        return Err(format!("the port `{name}` is on the subject only"));
    }
    Ok(reference.values().map(|p| (*p).clone()).collect())
}

#[cfg(test)]
mod tests {
    use super::*;

    fn port(name: &str, width: usize, input: bool) -> Port {
        let name = name.to_owned();
        Port { name, width, input }
    }

    #[test]
    fn the_header_gives_the_ports() {
        let header = "    VL_IN8(&clock__0240clk,0,0);\n    VL_OUT16(&q,15,0);\n    \
                      VL_INW(&wide,99,0,4);\n    VL_OUT8(&reg__024__024x,0,0);\n";
        let found = ports(header).unwrap();
        let found = found.iter();
        let found = found.map(|p| format!("{} {} {}", p.name, p.width, p.input));
        let expected = "clock$0clk 1 true, q 16 false, wide 100 true, reg$$x 1 false";
        assert_eq!(found.collect::<Vec<_>>().join(", "), expected);
        assert!(ports("VL_INOUT8(&b,0,0);").is_err());
    }

    #[test]
    fn the_reset_of_the_model_gives_the_variables_below_the_top() {
        let code = "    vlSelf->clock = VL_SCOPED_RAND_RESET_I(1, __VscopeHash, 5ull);\n    \
            vlSelf->outer__DOT__acc = VL_SCOPED_RAND_RESET_I(4, __VscopeHash, 1ull);\n    \
            for (int __Vi0 = 0; __Vi0 < 4; ++__Vi0) {\n        \
            vlSelf->outer__DOT__u__DOT__mm[__Vi0] = VL_SCOPED_RAND_RESET_I(8, __VscopeHash, 2ull);\n    \
            }\n    \
            VL_SCOPED_RAND_RESET_W(100, vlSelf->outer__DOT__g__BRA__1__KET____DOT__w__024q, __VscopeHash, 3ull);\n    \
            vlSelf->__Vtrigprevexpr___TOP__clock__0 = VL_SCOPED_RAND_RESET_I(1, __VscopeHash, 4ull);\n";
        let found = variables(code).unwrap();
        let found = found.iter();
        let found = found.map(|v| format!("{} {} {:?}", v.path, v.width, v.words));
        let expected = "acc 4 [], u.mm 8 [4], g[1].w$q 100 []";
        assert_eq!(found.collect::<Vec<_>>().join(", "), expected);
    }

    #[test]
    fn a_path_is_a_list_of_escaped_names() {
        assert_eq!(reference("u.m[3]"), "dut.\\u .\\m [3]");
        assert_eq!(reference("begin.reg$$q"), "dut.\\begin .\\reg$$q ");
        assert_eq!(decode("a___05Fb__024__0"), "a__b$__0");
    }

    #[test]
    fn the_data_ports_pair_by_name() {
        let clocks = ["clock".to_owned()];
        let controls = Controls {
            clocks: &clocks,
            reset: Some(("reset", true)),
        };
        let reference = [
            port("clock", 1, true),
            port("reset", 1, true),
            port("a", 4, true),
            port("q", 4, false),
        ];
        let found = data_ports([&reference, &reference], [&controls, &controls]);
        assert_eq!(found, Ok(vec![port("a", 4, true), port("q", 4, false)]));
        let mut subject = reference.to_vec();
        subject[3].width = 5;
        let error = |sides: [&[Port]; 2]| data_ports(sides, [&controls, &controls]).unwrap_err();
        let text = error([&reference, &subject]);
        assert_eq!(text, "the port `q` differs: a width or a direction");
        subject.pop();
        let text = error([&reference, &subject]);
        assert_eq!(text, "the port `q` is on the reference only");
        let text = error([&reference[2..], &reference[2..]]);
        assert_eq!(text, "`clock` is no port");
    }

    #[test]
    fn the_testbench_reads_the_start_values_and_then_the_steps() {
        let clocks = ["clock".to_owned()];
        let controls = Controls {
            clocks: &clocks,
            reset: Some(("reset", true)),
        };
        let data = [port("a", 4, true), port("q", 4, false)];
        let variable = |path: &str, width, words| {
            let path = path.to_owned();
            Deposit::Variable(Variable { path, width, words })
        };
        let deposits = [
            Deposit::Line(vec![reference("r"), format!("{}[1:0]", reference("s"))]),
            variable("u.h", 4, Vec::new()),
            variable("u.m", 8, vec![4]),
        ];
        let text = testbench("top", &controls, &data, &[], &deposits);
        for part in [
            "  logic c0 = 1'b0;\n  logic r = 1'b0;\n  logic [3:0] p0 = '0;\n  wire [3:0] p1;\n",
            "  \\top  dut (.\\clock (c0), .\\reset (r), .\\a (p0), .\\q (p1));\n",
            "  logic [$bits({dut.\\r , dut.\\s [1:0]})-1:0] d0;\n  logic [4-1:0] d1;\n",
            "      $display(\"w %0d\", $bits(d2));\n      $finish;\n",
            "    {dut.\\r , dut.\\s [1:0]} = d0;\n",
            "    force dut.\\u .\\h  = d1;\n    release dut.\\u .\\h ;\n",
            "    foreach (dut.\\u .\\m [i0]) begin\n      code = $fscanf(fd, \"%h\", d2);\n      \
             dut.\\u .\\m [i0] = d2;\n    end\n",
            "    // The values.\n    code = $fscanf(fd, \"%h\", d0);\n",
            "      code = $fscanf(fd, \"%h\", c0);\n      #1;\n      code = $fscanf(fd, \"%h\", r);\n      \
             code = $fscanf(fd, \"%h\", p0);\n      #1;\n      $display(\"= %h\", p1);\n",
        ] {
            assert!(text.contains(part), "{part}\n{text}");
        }
    }

    #[test]
    fn a_free_input_reads_a_new_random_value_in_each_step() {
        let clocks = ["clock".to_owned()];
        let controls = Controls {
            clocks: &clocks,
            reset: None,
        };
        let data = [port("d", 2, true), port("q", 4, false)];
        let solos = [Lone {
            name: "e".to_owned(),
            width: 40,
            bound: Bound::Any,
        }];
        let text = testbench("top", &controls, &data, &solos, &[]);
        for part in [
            "  logic [39:0] f0;\n",
            "  \\top  dut (.\\clock (c0), .\\d (p0), .\\q (p1), .\\e (f0));\n",
            "      code = $fscanf(fd, \"%h\", p0);\n      f0 = {$urandom, $urandom};\n      #1;\n",
            "      $display(\"= %h\", p1);\n",
        ] {
            assert!(text.contains(part), "{part}\n{text}");
        }
    }

    #[test]
    fn a_port_of_one_side_has_its_tie_its_clock_or_a_shown_constant() {
        let clocks = ["clock".to_owned()];
        let controls = Controls {
            clocks: &clocks,
            reset: None,
        };
        let data = [port("q", 4, false)];
        let solo = |name: &str, width, bound| Lone {
            name: name.to_owned(),
            width,
            bound,
        };
        let solos = [
            solo("t", 2, Bound::Tie("2'b01".to_owned())),
            solo("g", 1, Bound::Clock(0)),
            solo("k", 3, Bound::Constant),
        ];
        let text = testbench("top", &controls, &data, &solos, &[]);
        for part in [
            "  wire [2:0] k2;\n",
            "  \\top  dut (.\\clock (c0), .\\q (p0), .\\t (2'b01), .\\g (c0), .\\k (k2));\n",
            "      $display(\"= %h %h\", p0, k2);\n",
        ] {
            assert!(text.contains(part), "{part}\n{text}");
        }
    }
}
