module

public import Cyc22EraseLiveTests
public import Cyc22EraseSplitTrace
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Algebra.BigOperators.Ring.Finset

public section

noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.LiveTwo
open scoped BigOperators Classical
open Split.Dyad (chi chi_add)

variable {q : ℂ} {M : Finset K11} {l m : K11}

/-- Multiplicity of the specified value under a map on the key set. -/
@[expose] def tick (M : Finset K11) (a : K11 → K11) (t : K11) : ℤ :=
  ∑ x ∈ M, if a x = t then 1 else 0

/-- Difference of multiplicities before and after adding the running key. -/
@[expose] def signed (M : Finset K11) (y t : K11) : ℤ :=
  tick M (fun x => (1-x)*y) t - tick M (fun x => (1-x)*y + x) t

/-- Multiplicity under the affine map with the zero key included. -/
@[expose] def target (M : Finset K11) (y t : K11) : ℤ :=
  tick (insert 0 M) (fun x => (1-x)*y) t

theorem tick_value {K : Type} [CommRing K] (M : Finset K11)
    (a : K11 → K11) (f : K11 → K) :
    (∑ t, (tick M a t : K) * f t) = ∑ x ∈ M, f (a x) := by
  simp only [tick, Int.cast_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl ?_
  intro x _
  calc
    _ = ∑ t : K11, if a x = t then f t else 0 := by
      refine Finset.sum_congr rfl ?_
      intro t _
      by_cases e : a x = t <;> simp [e]
    _ = _ := by simp

theorem signed_value {K : Type} [CommRing K] (M : Finset K11)
    (y : K11) (f : K11 → K) :
    (∑ t, (signed M y t : K) * f t) =
      ∑ x ∈ M, (f ((1-x)*y) - f ((1-x)*y+x)) := by
  simp only [signed, Int.cast_sub, sub_mul, Finset.sum_sub_distrib, tick_value]

theorem at_character (hq : IsPrimitiveRoot q 22) (M : Finset K11) (y : K11) :
    (∑ t, (signed M y t : ℂ) * chi q t) = flux q M y := by
  rw [signed_value, flux]
  refine Finset.sum_congr rfl ?_
  intro x _
  rw [chi_add hq, mul_sub, mul_one]

theorem weight_zero (M : Finset K11) (y : K11) : ∑ t, signed M y t = 0 := by
  simpa using signed_value M y (fun _ => (1 : ℤ))

theorem equal_digits (hq : IsPrimitiveRoot q 22) (same : flux q M l = flux q M m) :
    ∀ t : K11, signed M l t = signed M m t := by
  let w : K11 → ℤ := fun t => signed M l t - signed M m t
  have z : (∑ t, (w t : ℂ) * chi q t) = 0 := by
    simp only [w, Int.cast_sub, sub_mul, Finset.sum_sub_distrib, at_character hq, same, sub_self]
  have flat (t : K11) : w t = w 0 := by
    simpa [Split.Trace.fold] using Split.Trace.same_fold hq w (fun j => j) z t
  have mass_zero : (∑ t, w t) = 0 := by
    simp only [w, Finset.sum_sub_distrib, weight_zero, sub_self]
  have scale : (∑ t, w t) = 11 * w 0 := by
    calc
      _ = ∑ _t : K11, w 0 := Finset.sum_congr rfl (fun t _ => flat t)
      _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, show Fintype.card K11 = 11 by decide]
        simp
  have null : w 0 = 0 :=
    (mul_eq_zero.mp (scale.symm.trans mass_zero)).resolve_left (by decide)
  intro t
  exact sub_eq_zero.mp ((flat t).trans null)

theorem reject_right (hq : IsPrimitiveRoot q 22) (off : 1 ∉ M)
    (ok : flux q M l + (1 - chi q 1) ≠ 0) :
    ¬∀ t : K11, signed (insert 1 M) l t = 0 := by
  intro bad
  have killed : flux q (insert 1 M) l = 0 := by
    rw [← at_character hq]
    simp [bad]
  apply ok
  rw [flux, Finset.sum_insert off, sub_self, zero_mul, chi_zero, one_mul] at killed
  rw [add_comm]
  exact killed

theorem reject_left (q : ℂ) (ok : mass q M l ≠ mass q M m) :
    ¬∀ t : K11, target M l t = target M m t := by
  intro bad
  have read (y : K11) : (∑ t, (target M y t : ℂ) * chi q t) = mass q M y :=
    tick_value (insert 0 M) (fun x => (1-x)*y) (chi q)
  apply ok
  rw [← read l, ← read m]
  exact Finset.sum_congr rfl (fun t _ => by rw [bad t])

/-- Equal signed counts with nonzero augmented counts and distinct target distributions. -/
abbrev Tickets (M : Finset K11) (l m : K11) : Prop :=
  (∀ t : K11, signed M l t = signed M m t) ∧
  (¬∀ t : K11, signed (insert 1 M) l t = 0) ∧
  (¬∀ t : K11, target M l t = target M m t)

theorem tickets (hq : IsPrimitiveRoot q 22) (keys : Keys M l m)
    (line : FlagsAt q M l m) : Tickets M l m :=
  ⟨equal_digits hq line.1, reject_right hq keys.2.2.2.1 line.2.2.1, reject_left q line.2.2.2⟩

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.LiveTwo
end
