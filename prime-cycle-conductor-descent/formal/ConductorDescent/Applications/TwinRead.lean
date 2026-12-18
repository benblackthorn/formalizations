module

public import ConductorDescent.Applications.TwinPlacement

/-!
# Reading a trit word back as two masks

A nonzero trit marks the support. Its magnitude marks
the double sites. The sign is positive whenever present.
-/

public section

namespace ConductorDescent.Twin

open Motion DigitCheck

open Triples

/-- Recovered simple sites. -/
@[expose]
def simple (x : ℕ → Lanes) (j : ℕ) := (x j).nz ^^^ twice x j

/-- A bit position with the prescribed weights. -/
@[expose]
def Reads (x : ℕ → Lanes) (p : ℕ) (S D : Part) : Prop :=
  ∀ j < 29, (x j).atBit p = weight S D j

variable {L S D : Part} {x : ℕ → Lanes} {p : ℕ}

private theorem magnitude : ∀ z t n : Bool,
    (value z t n = 0 → z = false) ∧
    (value z t n = 1 → z = true ∧ t = false ∧ n = false) ∧
    (value z t n = 2 → z = true ∧ t = true ∧ n = false) := by decide

theorem Reads.bits (h : Reads x p S D) (hd : Disjoint S D) {j : ℕ} (hj : j < 29) :
    ((x j).nz.testBit p = true ↔ (j : ZMod 29) ∈ S ∪ D) ∧
    ((twice x j).testBit p = true ↔ (j : ZMod 29) ∈ D) ∧
    ((simple x j).testBit p = true ↔ (j : ZMod 29) ∈ S) ∧
    ((x j).nz &&& (x j).neg).testBit p = false := by
  have he := h j hj
  have hh := magnitude ((x j).nz.testBit p) ((x j).two.testBit p) ((x j).neg.testBit p)
  unfold Lanes.atBit weight ink at he
  simp only [simple, twice, Nat.testBit_xor, Nat.testBit_and, Finset.mem_union]
  by_cases hs : (j : ZMod 29) ∈ S
  · have hn := Finset.disjoint_left.mp hd hs
    simp only [hs, hn, ite_false, ite_true, mul_zero, add_zero] at he
    obtain ⟨hz, ht, he'⟩ := hh.2.1 he
    simp [hz, ht, he', hs, hn]
  by_cases ht : (j : ZMod 29) ∈ D
  · simp only [hs, ht, ite_false, ite_true, mul_one, zero_add] at he
    obtain ⟨hz, ht', he'⟩ := hh.2.2 he
    simp [hz, ht', he', hs, ht]
  simp only [hs, ht, ite_false, mul_zero, add_zero] at he
  simp [hh.1 he, hs, ht]

theorem Reads.unpack (h : Reads x p S D) (hd : Disjoint S D) :
    read (fun j => (x j).nz) p = S ∪ D ∧
    read (twice x) p = D ∧ read (simple x) p = S := by
  refine ⟨?_, ?_, ?_⟩ <;> ext i <;> rw [mem_read]
  · simpa only [ZMod.natCast_zmod_val] using (h.bits hd i.val_lt).1
  · simpa only [ZMod.natCast_zmod_val] using (h.bits hd i.val_lt).2.1
  simpa only [ZMod.natCast_zmod_val] using (h.bits hd i.val_lt).2.2.1

end ConductorDescent.Twin
