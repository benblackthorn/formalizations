module

public import ConductorDescent.Applications.UnequalSizes
public import ConductorDescent.Applications.UnequalRecover

/-!
# Recovering the two support sets

A reconstructed word determines both sets literally.
The two slices cover the largest ternary search as well.
-/

public section

namespace ConductorDescent.Unequal

open Motion DigitCheck

open Triples

/-- The anchor and both support sets read at this position. -/
@[expose]
def result (a w d b p : ℕ) : Twin.Triple :=
  (seed (a + (b + p) % w), read (pos (words a w d) b) p, read (neg (words a w d) b) p)

/-- Correct reconstruction of the signed difference. -/
@[expose]
def Reads (x : ℕ → Lanes) (p : ℕ) (P Q : Part) : Prop :=
  ∀ i < 29, (x i).atBit p = (ink P - ink Q) i

variable {A P Q : Part} {p b i : ℕ} {x : ℕ → Lanes}

theorem Difference.small (h : Difference A P Q) (j : ZMod 29) : Small ((ink P - ink Q) j) := by
  by_cases hp : j ∈ P
  · exact .inr (.inl (by simp [ink, hp, Finset.disjoint_left.mp h.separate hp]))
  by_cases hq : j ∈ Q
  · exact .inr (.inr (by simp [ink, hp, hq]))
  exact .inl (by simp [ink, hp, hq])

private theorem bits_table (z t s : Bool) :
    (value z t s = 0 → z = false) ∧
    (value z t s = 1 → z = true ∧ t = false ∧ s = false) ∧
    (value z t s = -1 → z = true ∧ t = false ∧ s = true) := by
  revert z t s
  decide

theorem Reads.bits (h : Reads x (b + p) P Q) (hd : Disjoint P Q) (hi : i < 29) :
    ((pos x b i).testBit p = true ↔ (i : ZMod 29) ∈ P) ∧
    ((neg x b i).testBit p = true ↔ (i : ZMod 29) ∈ Q) ∧
    ((x i).nz &&& (x i).two).testBit (b + p) = false := by
  have he := h i hi
  have hh := bits_table ((x i).nz.testBit (b + p)) ((x i).two.testBit (b + p))
    ((x i).neg.testBit (b + p))
  simp only [Lanes.atBit, Pi.sub_apply, ink] at he
  simp only [pos, neg, Nat.testBit_xor, Nat.testBit_shiftRight, Nat.testBit_and]
  by_cases hp : (i : ZMod 29) ∈ P
  · have hq := Finset.disjoint_left.mp hd hp
    simp only [hp, hq, ite_false, ite_true, sub_zero] at he
    obtain ⟨hz, ht, hs⟩ := hh.2.1 he
    simp [hz, ht, hs, hp, hq]
  by_cases hq : (i : ZMod 29) ∈ Q
  · simp only [hp, hq, ite_false, ite_true, zero_sub] at he
    obtain ⟨hz, ht, hs⟩ := hh.2.2 he
    simp [hz, ht, hs, hp, hq]
  simp only [hp, hq, ite_false, sub_zero] at he
  simp [hh.1 he, hp, hq]

theorem Reads.unpack (h : Reads x (b + p) P Q) (hd : Disjoint P Q) :
    read (pos x b) p = P ∧ read (neg x b) p = Q := by
  constructor <;> ext j <;> rw [mem_read]
  · simpa only [ZMod.natCast_zmod_val] using (h.bits hd j.val_lt).1
  simpa only [ZMod.natCast_zmod_val] using (h.bits hd j.val_lt).2.1

end ConductorDescent.Unequal
