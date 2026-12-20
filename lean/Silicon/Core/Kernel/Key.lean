-- SPDX-License-Identifier: Apache-2.0

/-!
The key of a name for the kernel forms of the checker (#585). The kernel compares two `Nat`
values with one GMP operation, but it compares two strings character by character. The key packs
the UTF-8 bytes of the name, with no decode. The byte form of the name pattern reads the same
bytes. A name is ASCII, so each of its characters is one byte.
-/
namespace Silicon.Core.Kernel

/-! The leading 1 keeps the number of the bytes, so two byte lists have two keys. -/
def pack : List UInt8 → Nat
  | [] => 1
  | b :: bs => pack bs * 256 + b.toNat
termination_by structural bs => bs

def key (s : String) : Nat := pack s.toByteArray.data.toList

/-! ## The name pattern on bytes -/
def startByte (b : UInt8) : Bool :=
  (65 ≤ b.toNat && b.toNat ≤ 90) || (97 ≤ b.toNat && b.toNat ≤ 122) || b.toNat == 95

def fieldByte (b : UInt8) : Bool := startByte b || (48 ≤ b.toNat && b.toNat ≤ 57)

/-! `fieldsRest` on bytes: the byte 36 is `$`. -/
def restBytes : List UInt8 → Bool
  | [] => true
  | b :: bs =>
    (if b.toNat == 36 then (match bs with | d :: _ => fieldByte d | [] => false)
      else fieldByte b) && restBytes bs
termination_by structural bs => bs

def nameBytes : List UInt8 → Bool
  | [] => false
  | b :: bs => startByte b && restBytes bs

/-! `namePattern` on the UTF-8 bytes of the name. -/
def valid (s : String) : Bool := nameBytes s.toByteArray.data.toList

end Silicon.Core.Kernel
