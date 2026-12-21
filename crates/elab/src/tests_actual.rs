// SPDX-License-Identifier: Apache-2.0
//! The cases of `Silicon.Source.Test.Actual` in Lean that need the lowering: the text of the
//! actual module follows the canonical `.sil` text (contracts spec, section 5.1), so a changed
//! `.sil` changes the digest of the module, and a design with an extern is `C002`.

use crate::Budget;
use crate::tests_flatten::lowered;
use core_ir::text::{canonicalize, print};
use package::sha256::{hash, hex};

const COUNTER: &str = "module Counter(comptime W: Nat) {
    input enable: Bool;
    output value: UInt[W];
    reg count: UInt[W] = 0;
    count := if (enable) { count +% 1 } else { count };
    value := count;
}
";

/// The canonical `.sil` text of `src` with the top `top`, and the digest of its actual module.
fn sil_and_digest(src: &str, top: &str) -> (String, String) {
    let (design, low) = lowered(src, top, Budget::default().fuel).unwrap();
    let canonical = canonicalize(&low.design);
    let text = design.actual(&canonical).unwrap().unwrap();
    (print(&canonical), hex(&hash(text.as_bytes())))
}

#[test]
fn a_changed_sil_changes_the_digest_of_the_actual_module() {
    let (sil, digest) = sil_and_digest(COUNTER, "Counter(4)");
    assert_eq!(
        sil_and_digest(COUNTER, "Counter(4)"),
        (sil.clone(), digest.clone())
    );
    let changed = COUNTER.replace("count +% 1", "count +% 2");
    let (other_sil, other_digest) = sil_and_digest(&changed, "Counter(4)");
    assert_ne!(sil, other_sil);
    assert_ne!(digest, other_digest);
}

#[test]
fn the_actual_module_holds_the_literal_and_the_projection() {
    let (design, low) = lowered(COUNTER, "Counter(4)", Budget::default().fuel).unwrap();
    let text = design.actual(&canonicalize(&low.design)).unwrap().unwrap();
    assert!(text.starts_with(
        "import Silicon.Contract.Actual.Proof.Kernel\n\nnamespace SiliconActual.«Counter$4»\n"
    ));
    assert!(text.contains(
        "theorem checked : Silicon.Contract.Actual.accepts design schema = true :=\n  \
         Silicon.Contract.Actual.checkK_sound (by decide +kernel)\n"
    ));
    assert!(
        text.contains("      .assign default \"value\" (.ref default \"count\")]⟩], default⟩\n")
    );
    assert!(text.contains(
        "noncomputable def reg.«count» : machine.State → BitVec 4 :=\n  \
         Silicon.Contract.Actual.reg design schema checked \"Counter$4\" [] \"count\" 4\n"
    ));
    assert!(text.ends_with("end SiliconActual.«Counter$4»\n"));
}

/// A top with two domains has an actual module (contracts spec, section 11): its Lean schema has
/// one event for each domain, and each port has the index of its declared domain. The command
/// `contract` gives no line for a top without an attachment.
#[test]
fn a_top_with_two_domains_has_events_and_the_place_of_each_port() {
    let src = "module Two() domains(a, b) {
    input x: UInt[8] in a;
    input z: UInt[8] in b;
    output q: UInt[8] in b;
    reg s: UInt[8] in b = 1;
    s := s +% z;
    q := s;
}
";
    let (design, low) = lowered(src, "Two()", Budget::default().fuel).unwrap();
    let text = design.actual(&canonicalize(&low.design)).unwrap().unwrap();
    let schema = "  ⟨2, 2, [\n    ⟨(.uint 8), (.domain 0)⟩,\n    ⟨(.uint 8), (.domain 1)⟩], [\n    \
                  ⟨(.uint 8), (.domain 1)⟩]⟩";
    assert!(text.contains(schema), "{text}");
    assert_eq!(design.contract(), None);
}
