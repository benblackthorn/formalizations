module

public import ConductorDescent.Applications.UnequalReading

/-!
# The two slices contain all physical differences

The full assignment index has the anchor address as its
remainder. Splitting it at the capacity of a counting word
does not change that address.
-/

public section

namespace ConductorDescent.Unequal

open Motion DigitCheck

open Triples

/-- Results decoded from one slice of ternary assignments. -/
@[expose]
def slice (a w d b : ℕ) : Finset Twin.Triple :=
  ((Finset.range OddCatalog.width).filter fun i =>
    (keep a w d b).testBit i).image (result a w d b)

/-- Both slices when the first one is insufficient. -/
@[expose]
def union (a w d : ℕ) : Finset Twin.Triple :=
  slice a w d 0 ∪ if w * 3 ^ d ≤ OddCatalog.width then ∅ else slice a w d OddCatalog.width

variable {P Q : Part} {a w d b p o : ℕ}

private theorem in_slice (h : Difference (seed (a + p)) P Q) (hp : p < w)
    (ho : o < 3 ^ d) (he : Reads (words a w d) (o * w + p) P Q)
    (hl : b ≤ o * w + p) (hh : o * w + p < b + OddCatalog.width) :
    (seed (a + p), P, Q) ∈ slice a w d b := by
  let i := o * w + p - b
  have hi : i < OddCatalog.width := by unfold i; omega
  have hb : b + i = o * w + p := Nat.add_sub_cancel' hl
  rw [← hb] at he
  obtain ⟨h₁, h₂⟩ := he.unpack h.separate
  refine Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi, ?_⟩, ?_⟩
  · let x := words a w d
    have hn : (Plane.anyBit (fun j => (x j).nz &&& (x j).two) 29).testBit (b + i) = false := by
      apply Bool.eq_false_iff.mpr
      rintro hx
      obtain ⟨j, hj, hu⟩ := Plane.anyBit_iff.mp hx
      exact Bool.false_ne_true ((he.bits h.separate hj).2.2.symm.trans hu)
    have hr : b + i < w * 3 ^ d := hb.symm ▸ field_bound hp ho
    rw [keep, Nat.testBit_and, Nat.testBit_and, Nat.testBit_xor,
      Nat.testBit_shiftRight, Nat.testBit_shiftRight, mask_bit hr, OddCatalog.space_bit hi, hn,
      Bool.true_xor, Bool.not_false, Bool.true_and, Bool.true_and, sizes_bit hi, h₁, h₂]
    exact h.fit
  rw [result, h₁, h₂, hb, Nat.mul_comm o w, Nat.mul_add_mod, Nat.mod_eq_of_lt hp]

theorem Difference.mem (h : Difference (seed (a + p)) P Q) (hp : p < w)
    (hv : valid a w d = true) : (seed (a + p), P, Q) ∈ union a w d := by
  obtain ⟨o, ho, hx⟩ := reconstruct (h.solve hp) hp hv (fun _ _ => h.small _)
  have he : Reads (words a w d) (o * w + p) P Q := hx
  have hi := field_bound hp ho
  simp only [valid, Bool.and_eq_true, decide_eq_true_eq] at hv
  rw [union, Finset.mem_union]
  by_cases hb : o * w + p < OddCatalog.width
  · exact .inl (in_slice h hp ho he (by omega) (by omega))
  right
  rw [ite_eq_right (by omega)]
  exact in_slice h hp ho he (by omega) (by omega)

theorem slice_card (a w d b : ℕ) : (slice a w d b).card ≤ OddCatalog.pop (keep a w d b) := by
  rw [OddCatalog.pop_count]
  exact Finset.card_image_le

end ConductorDescent.Unequal
