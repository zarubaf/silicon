-- SPDX-License-Identifier: Apache-2.0
import Silicon.Core.Names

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

private theorem pack_pos : ∀ l : List UInt8, 1 ≤ pack l
  | [] => Nat.le_refl 1
  | b :: l => by have := pack_pos l; simp only [pack]; omega

theorem pack_injective : ∀ {l l' : List UInt8}, pack l = pack l' → l = l'
  | [], [], _ => rfl
  | [], b :: l', h => by have := pack_pos l'; simp only [pack] at h; omega
  | b :: l, [], h => by have := pack_pos l; simp only [pack] at h; omega
  | a :: l, b :: l', h => by
    simp only [pack] at h
    have ha : a.toNat < 256 := UInt8.toNat_lt a
    have hb : b.toNat < 256 := UInt8.toNat_lt b
    have e1 : pack l = pack l' := by omega
    have e2 : a.toNat = b.toNat := by omega
    rw [pack_injective e1, UInt8.toNat_inj.mp e2]

theorem key_injective {s t : String} (h : key s = key t) : s = t :=
  String.toByteArray_inj.mp (ByteArray.ext (Array.toList_inj.mp (pack_injective h)))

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

private def byte (c : Char) : UInt8 := UInt8.ofNat c.toNat

private theorem ascii_table : ∀ i : Fin 128,
    nameStart (Char.ofNat i) = startByte (UInt8.ofNat i) ∧
    fieldChar (Char.ofNat i) = fieldByte (UInt8.ofNat i) ∧
    (Char.ofNat i == '$') = ((UInt8.ofNat i).toNat == 36) := by
  decide +kernel

private theorem ascii (c : Char) (h : c.toNat < 128) :
    nameStart c = startByte (byte c) ∧ fieldChar c = fieldByte (byte c) ∧
      (c == '$') = ((byte c).toNat == 36) := by
  have := ascii_table ⟨c.toNat, h⟩
  simp only [Char.ofNat_toNat] at this
  exact this

private theorem startByte_lt {b : UInt8} (h : startByte b = true) : b.toNat < 128 := by
  simp only [startByte, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  omega

private theorem fieldByte_lt {b : UInt8} (h : fieldByte b = true) : b.toNat < 128 := by
  simp only [fieldByte, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with h | h
  · exact startByte_lt h
  · omega

private theorem restBytes_lt : ∀ {bs : List UInt8}, restBytes bs = true → ∀ b ∈ bs, b.toNat < 128
  | [], _, _, hb => by simp at hb
  | b :: bs, h, x, hx => by
    simp only [restBytes, Bool.and_eq_true] at h
    rcases List.mem_cons.mp hx with rfl | hx
    · by_cases hd : x.toNat = 36
      · omega
      · have : (x.toNat == 36) = false := by simpa using hd
        rw [this] at h
        exact fieldByte_lt h.1
    · exact restBytes_lt h.2 x hx

private theorem nameBytes_lt {bs : List UInt8} (h : nameBytes bs = true) :
    ∀ b ∈ bs, b.toNat < 128 := by
  cases bs with
  | nil => simp [nameBytes] at h
  | cons b bs =>
    simp only [nameBytes, Bool.and_eq_true] at h
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact startByte_lt h.1
    · exact restBytes_lt h.2 x hx

private theorem encode_ascii (c : Char) (h : c.toNat < 128) :
    String.utf8EncodeChar c = [byte c] := by
  have hv : c.val.toNat ≤ 127 := Nat.le_of_lt_succ h
  simp only [String.utf8EncodeChar, hv, ↓reduceIte]
  rfl

private theorem encode_wide (c : Char) (h : 128 ≤ c.toNat) :
    ∃ b rest, String.utf8EncodeChar c = b :: rest ∧ 128 ≤ b.toNat := by
  have hv : ¬ c.val.toNat ≤ 127 := fun e => absurd h (Nat.not_le.mpr (Nat.lt_succ_of_le e))
  simp only [String.utf8EncodeChar, hv, ↓reduceIte]
  split
  · exact ⟨_, _, rfl, by simp only [UInt8.toNat_ofNat', Nat.reducePow]; omega⟩
  · split
    · exact ⟨_, _, rfl, by simp only [UInt8.toNat_ofNat', Nat.reducePow]; omega⟩
    · exact ⟨_, _, rfl, by simp only [UInt8.toNat_ofNat', Nat.reducePow]; omega⟩

private theorem encode_bytes (l : List Char)
    (h : ∀ b ∈ l.flatMap String.utf8EncodeChar, b.toNat < 128) :
    l.flatMap String.utf8EncodeChar = l.map byte ∧ ∀ c ∈ l, c.toNat < 128 := by
  induction l with
  | nil => simp
  | cons c l ih =>
    simp only [List.flatMap_cons, List.mem_append] at h
    obtain ⟨e, hl⟩ := ih (fun b hb => h b (.inr hb))
    have hc : c.toNat < 128 := by
      apply Classical.byContradiction
      intro hc
      obtain ⟨b, rest, he, hb⟩ := encode_wide c (by omega)
      have := h b (.inl (by simp [he]))
      omega
    refine ⟨by simp [List.flatMap_cons, encode_ascii c hc, e], ?_⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact hc
    · exact hl x hx

private theorem restBytes_map : ∀ (l : List Char), (∀ c ∈ l, c.toNat < 128) →
    restBytes (l.map byte) = fieldsRest l
  | [], _ => rfl
  | c :: l, h => by
    obtain ⟨-, hf, hd⟩ := ascii c (h c (by simp))
    have ih := restBytes_map l (fun x hx => h x (by simp [hx]))
    simp only [List.map_cons, restBytes, fieldsRest, ih, ← hd, ← hf]
    cases l with
    | nil => rfl
    | cons c' l =>
      obtain ⟨-, hf', -⟩ := ascii c' (h c' (by simp))
      simp only [List.map_cons, hf']

private theorem toByteArray_list (s : String) :
    s.toByteArray.data.toList = s.toList.flatMap String.utf8EncodeChar := by
  have h := String.toByteArray_ofList (l := s.toList)
  rw [String.ofList_toList] at h
  rw [h, List.utf8Encode, List.toList_data_toByteArray]

theorem valid_namePattern {s : String} (h : valid s = true) : namePattern s = true := by
  unfold valid at h
  rw [toByteArray_list] at h
  obtain ⟨e, hc⟩ := encode_bytes s.toList (nameBytes_lt h)
  rw [e] at h
  unfold namePattern
  generalize s.toList = l at h hc ⊢
  cases l with
  | nil => simp [nameBytes] at h
  | cons c cs =>
    obtain ⟨hs, -, -⟩ := ascii c (hc c (by simp))
    simp only [List.map_cons, nameBytes, Bool.and_eq_true] at h
    show (nameStart c && fieldsRest cs) = true
    rw [hs, ← restBytes_map cs (fun x hx => hc x (by simp [hx]))]
    simp [h.1, h.2]

end Silicon.Core.Kernel
