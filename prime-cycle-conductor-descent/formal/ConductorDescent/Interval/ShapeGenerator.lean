module

public import ConductorDescent.Interval.ShapeForms
import ConductorDescent.Interval.MotionCombine

/-!
# Choice of one generator for the surviving labels

Each nonzero label has order exactly the obstructing prime.
The corresponding complex value is primitive, so the other two
labels are unique powers with exponents in the prime range.
-/

public section

namespace ConductorDescent.Interval.Shape

universe u v

open Boundary Finset Labels Motion ConductorDescent.Interval.Basis
open scoped Classical

variable {k p q : ℕ} {x y z : Label k}

theorem multiple_of_order (ord : addOrderOf x = q) (qp : q.Prime) (hit : q • y = 0) :
    ∃ i : ℕ, i < q ∧ y = (i : ℤ) • x := by
  have prim : IsPrimitiveRoot (value x) q := by
    apply (IsPrimitiveRoot.iff_def _ _).mpr
    refine ⟨?_, fun n h => ?_⟩
    · rw [← value_pow, ← ord, addOrderOf_nsmul_eq_zero, value_zero]
    rw [← value_pow] at h
    rw [← ord]
    exact addOrderOf_dvd_iff_nsmul_eq_zero.mpr (value_injective (h.trans value_zero.symm))
  have : NeZero q := ⟨qp.ne_zero⟩
  obtain ⟨i, hi, eq⟩ := prim.eq_pow_of_pow_eq_one (ξ := value y)
    (by rw [← value_pow, hit, value_zero])
  exact ⟨i, hi, by rw [natCast_zsmul]; exact value_injective (eq.symm.trans (value_pow _ _).symm)⟩

theorem residue (ord : addOrderOf x = q) (a b : ℤ) :
    a • x = b • x ↔ a % q = b % q := by
  rw [← sub_eq_zero, ← sub_smul, ← addOrderOf_dvd_iff_zsmul_eq_zero, ord,
    Int.emod_eq_emod_iff_emod_sub_eq_zero, Int.dvd_iff_emod_eq_zero]

theorem generators (w : Layout) (qp : q.Prime) (t : Three x y z)
    (h : Failure p q (w.first x y z) (w.second x y z)) :
    addOrderOf x = q ∧ (∃ u, p • u = x) ∧
      (∃ i : ℕ, i < q ∧ y = (i : ℤ) • x) ∧ ∃ j : ℕ, j < q ∧ z = (j : ℤ) • x := by
  have : Fact q.Prime := ⟨qp⟩
  have first : w.first x y z 0 = x := by
    rcases w with _ | (_ | (_ | _)) <;> rfl
  have nx : q • w.first x y z 0 = 0 := h.killed (.inl 0)
  have lift : ∃ u, p • u = w.first x y z 0 := h.lift (.inl 0)
  rw [first] at nx lift
  have ord := addOrderOf_eq_prime_iff.mpr ⟨nx, t.first⟩
  refine ⟨ord, lift, multiple_of_order ord qp ?_, multiple_of_order ord qp ?_⟩
  · cases w with
    | inl _ => exact h.killed (.inl 1)
    | inr v => rcases v with _ | (_ | _) <;> exact h.killed (.inl 2)
  cases w with
  | inl _ => exact h.killed (.inl 2)
  | inr v => rcases v with _ | (_ | _) <;> exact h.killed (.inr 0)

end ConductorDescent.Interval.Shape
