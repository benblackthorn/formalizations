module

public import ConductorDescent.Applications.UnequalMembers

/-!
# The proposed triples have zero skew

A comparison in each of the fourteen positive directions
suffices, since reversing the lag interchanges the factors.
-/

public section

namespace ConductorDescent.Unequal

open Motion DigitCheck

open Triples

variable {i : ℕ}

private def profile (i : ℕ) :=
  Twin.corr (ink (item i).1) (ink (item i).2.1 - ink (item i).2.2)

private theorem evaluate (i t : ℕ) :
    (product t).atBit i = profile i t := by
  rw [product, at_total, OddCatalog.sum_sites, profile, Twin.corr]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [at_times, at_mark, read_signs i (Nat.mod_lt _ (by decide))]
  simp only [ink, item, mem_read, ← ZMod.val_natCast, ZMod.natCast_zmod_val, Nat.cast_add]

private theorem forward (i : ℕ) {t : ℕ} (ht : 0 < t) (hu : t ≤ 14) :
    profile i t =
      profile i (-(t : ZMod 29)) := by
  have hn : ¬(diff (product t) (product (29 - t))).nz.testBit i = true := by
    intro he
    have hh : skewed.testBit i = true := by
      refine Plane.anyBit_iff.mpr ⟨t - 1, by omega, ?_⟩
      rwa [Nat.sub_add_cancel ht]
    rw [balanced, Nat.zero_testBit] at hh
    contradiction
  rw [at_nonzero, at_diff, evaluate, evaluate, Nat.cast_sub (show t ≤ 29 by omega),
    ZMod.natCast_self, zero_sub, not_ne_iff] at hn
  exact sub_eq_zero.mp hn

theorem placed (hi : i < 124000) : item i ∈ triples := by
  obtain ⟨h₁, h₂, h₃⟩ := separate i
  refine mem_triples.mpr ⟨reduced hi, card hi, h₁, h₂, h₃, fits hi, fun t => ?_⟩
  rw [Twin.delta, sub_eq_zero, ← Twin.opposite (ink (item i).1)]
  change profile i t = profile i (-t)
  by_cases ht : t = 0
  · rw [ht, neg_zero]
  have hn := t.val_lt
  have hp : 0 < t.val := Nat.pos_of_ne_zero (mt (ZMod.val_eq_zero _).mp ht)
  by_cases hu : t.val ≤ 14
  · simpa only [ZMod.natCast_zmod_val] using forward i hp hu
  have he := forward i (t := 29 - t.val) (by omega) (by omega)
  rw [Nat.cast_sub hn.le, ZMod.natCast_self, ZMod.natCast_zmod_val, zero_sub, neg_neg] at he
  exact he.symm

end ConductorDescent.Unequal
