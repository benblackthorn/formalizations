module

public import ConductorDescent.Applications.TwinMembers

/-!
# Skew and order of the proposed triples

Each proposed triple has zero skew in the fourteen positive
directions, hence also in their negatives. Its sorting bits
are determined by the triple. This verifies the lower count
and therefore the complete list.
-/

public section

namespace ConductorDescent.Twin

open Motion DigitCheck

open Triples

variable {i j : ℕ}

private theorem evaluate (i t : ℕ) :
    (measure t).atBit i = pairing (item i).1 (item i).2.1 (item i).2.2 t := by
  rw [measure, at_total, OddCatalog.sum_sites, pairing]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [at_times, at_mark, read_weights i (Nat.mod_lt _ (by decide))]
  simp only [ink, item, mem_read, ← ZMod.val_natCast, ZMod.natCast_zmod_val, Nat.cast_add]

private theorem forward (i : ℕ) {t : ℕ} (ht : 0 < t) (hu : t ≤ 14) :
    pairing (item i).1 (item i).2.1 (item i).2.2 t =
      pairing (item i).1 (item i).2.1 (item i).2.2 (-(t : ZMod 29)) := by
  have hn : ¬(diff (measure t) (measure (29 - t))).nz.testBit i = true := by
    intro he
    have hh : skewed.testBit i = true := by
      refine Plane.anyBit_iff.mpr ⟨t - 1, by omega, ?_⟩
      rwa [Nat.sub_add_cancel ht]
    rw [balanced, Nat.zero_testBit] at hh
    contradiction
  rw [at_nonzero, at_diff, evaluate, evaluate, Nat.cast_sub (show t ≤ 29 by omega),
    ZMod.natCast_self, zero_sub, not_ne_iff] at hn
  exact sub_eq_zero.mp hn

theorem placed (hi : i < 59803) : item i ∈ placements := by
  obtain ⟨h₁, h₂, h₃⟩ := separate i
  refine mem_placements.mpr ⟨normal_item hi, h₁, h₂, h₃, mass hi, fun t => ?_⟩
  by_cases ht : t = 0
  · rw [ht, neg_zero]
  have hn := t.val_lt
  have hp : 0 < t.val := Nat.pos_of_ne_zero (mt (ZMod.val_eq_zero _).mp ht)
  by_cases hu : t.val ≤ 14
  · simpa only [ZMod.natCast_zmod_val] using forward i hp hu
  have he := forward i (t := 29 - t.val) (by omega) (by omega)
  rw [Nat.cast_sub hn.le, ZMod.natCast_self, ZMod.natCast_zmod_val, zero_sub, neg_neg] at he
  exact he.symm

private theorem same_tag (hi : i < 59803) (hj : j < 59803) (h : item i = item j)
    (k : ℕ) (hk : k < 92) : (tag k).testBit i = (tag k).testBit j := by
  have hs (c : ℕ → ℕ) (he : read c i = read c j) (l : ℕ) (hl : l < 29) :
      (c l).testBit i = (c l).testBit j := by
    have hh := Finset.ext_iff.mp he (l : ZMod 29)
    rw [mem_read, mem_read, ZMod.val_natCast_of_lt hl] at hh
    exact Bool.eq_iff_iff.mpr hh
  rw [item, item, Prod.mk.injEq, Prod.mk.injEq] at h
  rw [tag]
  split
  · by_cases h₁ : k < 29
    · exact hs ten h.1 k h₁
    by_cases h₂ : k < 58
    · rw [← Nat.add_sub_cancel' (le_of_not_gt h₁)]
      exact hs once h.2.1 (k - 29) (by omega)
    rw [← Nat.add_sub_cancel' (le_of_not_gt h₂)]
    exact hs twiceSites h.2.2 (k - 58) (by omega)
  rw [Bool.eq_iff_iff, bit_size (width hi) (by omega), bit_size (width hj) (by omega), h.2.1]

theorem lookup {x : Triple} (h : x ∈ placements) : ∃ i < 59803, item i = x := by
  have hi : Set.InjOn item (Finset.range 59803) := by
    intro i ha j hb hs
    have h₁ := Finset.mem_range.mp ha
    have h₂ := Finset.mem_range.mp hb
    exact ordered (label := tag) (n := 59803) (d := 92) (by decide)
      sorted h₁ h₂ (same_tag h₁ h₂ hs)
  have he : (Finset.range 59803).image item = placements := by
    apply Finset.eq_of_subset_of_card_le
    · intro y hy
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hy
      exact placed (Finset.mem_range.mp hi)
    rw [Finset.card_image_of_injOn hi, Finset.card_range]
    exact upper
  rw [← he, Finset.mem_image] at h
  exact h.imp fun _ hi => ⟨Finset.mem_range.mp hi.1, hi.2⟩

end ConductorDescent.Twin
