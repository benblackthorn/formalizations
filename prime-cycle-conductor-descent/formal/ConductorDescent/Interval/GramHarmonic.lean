module

public import ConductorDescent.Interval.GramDeterminant
import Mathlib.Tactic.LinearCombination

/-!
# Relations along the three arms

For coefficients satisfying twice each value equals the sum of
its neighbours, successive elimination on an arm leaves a relation
at the first vertex. The three relations and the central relation
force every coefficient to be killed by the determinant.
-/

public section

namespace ConductorDescent.Interval.Gram

universe u

open Finset
open scoped Classical

variable {I : Type u} [Fintype I] {R : Type*} [CommRing R]

namespace Data

/-- The equations satisfied by coefficients modulo the row sum. -/
@[expose]
def Harmonic (A : Data I) (S : Finset (V I)) (m : V I → R) : Prop :=
  ∀ x ∈ S, 2 * m x = ∑ y ∈ A.nbr S x, m y

variable {A : Data I} {u z x y w : V I} {S T U W : Finset (V I)} {m : V I → R}

theorem Arm.recurrence (a : A.Arm S z T x) (s : A.Simple u S) (h : A.Harmonic S m) :
    ((T.card : R) + 1) * m x = T.card * m z ∧
    ∀ d : R, d * m z = 0 → d * m x = 0 → ∀ y ∈ T, d * m y = 0 := by
  induction T using Finset.strongInductionOn generalizing z x with
  | _ T ih =>
    have left := h x (a.sub a.start.1)
    have nz : z ∉ A.nbr (T.erase x) x :=
      fun hz => a.out (mem_of_mem_erase (mem_nbr.mp hz).1)
    rw [a.neighbors s, sum_insert nz] at left
    rw [a.size, Nat.cast_add, Nat.cast_one]
    by_cases rest : (T.erase x).Nonempty
    · obtain ⟨y, b⟩ := a.peel s rest
      rw [b.link, sum_singleton] at left
      obtain ⟨eq, all⟩ := ih _ (erase_ssubset a.start.1) b
      constructor
      · linear_combination (((T.erase x).card : R) + 1) * left + eq
      intro d hz hx t ht
      by_cases tx : t = x
      · exact tx.symm ▸ hx
      have hy : d * m y = 0 := by linear_combination -d * left + 2 * hx - hz
      exact all d hx hy t (mem_erase.mpr ⟨tx, ht⟩)
    have empty := not_nonempty_iff_eq_empty.mp rest
    rw [empty] at left ⊢
    simp only [nbr, filter_empty, sum_empty, add_zero] at left
    constructor
    · simp only [card_empty, Nat.cast_zero, zero_add]
      linear_combination left
    intro d _ hx t ht
    by_cases tx : t = x
    · exact tx.symm ▸ hx
    have mem := mem_erase.mpr (show t ≠ x ∧ t ∈ T from ⟨tx, ht⟩)
    rw [empty] at mem
    exact (notMem_empty _ mem).elim

private theorem central (a b c t x y w : R)
    (eq : 2 * t = x + y + w) (hx : a * x = (a - 1) * t)
    (hy : b * y = (b - 1) * t) (hw : c * w = (c - 1) * t) :
    (a * b + b * c + c * a - a * b * c) * t = 0 ∧
      (a * b + b * c + c * a - a * b * c) * x = 0 := by
  have edge : (b + c) * t = b * c * x := by
    linear_combination b * c * eq + c * hy + b * hw
  constructor
  · linear_combination a * edge + b * c * hx
  · linear_combination (b + c) * hx + (a - 1) * edge

theorem branch_annihilator (s : A.Simple u S) (h : A.Harmonic S m)
    (a : A.Arm S z T x) (b : A.Arm S z U y) (c : A.Arm S z W w)
    (eq : 2 * m z = m x + m y + m w) :
    let d : R := ↑(det (T.card + 1) (U.card + 1) (W.card + 1))
    d * m z = 0 ∧ ∀ v ∈ T, d * m v = 0 := by
  obtain ⟨ht, all⟩ := a.recurrence s h
  have hu := (b.recurrence s h).1
  have hw := (c.recurrence s h).1
  have same := central ((T.card : R) + 1) (U.card + 1) (W.card + 1)
    (m z) (m x) (m y) (m w) eq (by simpa using ht) (by simpa using hu) (by simpa using hw)
  simp only [det, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_natCast, Int.cast_one]
  exact ⟨same.1, all _ same.1 same.2⟩

end Data

end ConductorDescent.Interval.Gram
