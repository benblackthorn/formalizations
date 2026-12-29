module

public import Order25LinesShiftJoin
import Order25LinesMirrorBoost
import Order25LinesTameMass
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Combine the fixed counts and the correction term for reflections. -/

public section

namespace LegendrePairs.Order25.Lines.Orbit.Tame

attribute [local instance] LegendrePairs.Order25.Lines.primeFiveFact

open scoped Classical

open LegendrePairs.Order25.FourByFour (grid fixed)

theorem corrected_sum {X : Type} [Fintype X] (P : X → Prop) (b : ℕ) :
    (∑ x : X, b*(if P x then 5 else 1)) =
      b*Nat.card X + (4*b)*Nat.card {x : X // P x} := by
  have marked : (∑ x : X, if P x then 1 else 0) = Nat.card {x : X // P x} := by
    rw [Nat.card_eq_fintype_card,Fintype.card_subtype,← Finset.sum_filter]; simp
  calc
    _ = ∑ x : X, (b + (4*b)*(if P x then 1 else 0)) := by
      refine Finset.sum_congr rfl ?_
      intro x _
      by_cases hx : P x <;> simp only [hx,ite_true,ite_false] <;> ring
    _ = _ := by
      rw [Finset.sum_add_distrib,← Finset.mul_sum,marked]
      have s : (∑ _ : X, b) = b*Nat.card X := by
        rw [Nat.card_eq_fintype_card]
        simp [mul_comm]
      rw [s]

theorem mirror_cost (q : Nonzero5) (h : q.val ≠ 1) :
    fixed act (mirror,q,0) = if q.val = -1 then 55000 else 1500 := by
  let b : ℕ := if q.val = -1 then 625 else 125
  let P : Mirrors q → Prop := fun x => (spinMirror q).Extra x.val
  calc
    _ = ∑ x : Mirrors q, mass (spinMirror q).actor x.val :=
      fixed_stable (spinMirror q).actor
    _ = ∑ x : Mirrors q, b*(if P x then 5 else 1) := by
      refine Finset.sum_congr rfl ?_
      exact fun x _ => mass_mirror q h x.val x.property
    _ = b*Nat.card (Mirrors q) + (4*b)*Nat.card (Boosted q) := corrected_sum P b
    _ = _ := by
      rw [mirror_labels q h,boosted_size q]
      unfold b
      by_cases hn : q.val = -1 <;> simp [hn]

theorem mirror_scores : RemainingTame mirror .twoTwo := by
  intro q h
  rw [mirror_cost q h]
  by_cases hn : q.val = -1 <;> simp [hn,grid]

end LegendrePairs.Order25.Lines.Orbit.Tame
