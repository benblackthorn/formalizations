module

public import ConductorDescent.Interval.GramDivisibility
import Mathlib.Tactic.Linarith

/-!
# Each coordinate has a consistent sign

Opposite signs at a common coordinate would consume the entire
squared distance between two generators. Their difference would
then have all coordinates even, hence all coefficients even. Its
squared norm would be divisible by eight, contradicting the value four.
-/

public section

namespace ConductorDescent.Interval.Gram

universe u

open Finset
open scoped Classical

variable {I : Type u} [Fintype I] [Nonempty I]

namespace Data

variable {A : Data I} {u : V I} {S : Finset (V I)}
  {c : I → V I → ℤ}

theorem Simple.dot (s : A.Simple u S)
    (rep : ∀ i, A.B (combine S (c i)) = A.B (atom i)) (i j : I) :
    A.B (atom i) (atom j) = ∑ q ∈ A.axes S, coordinate (c i) q * coordinate (c j) q :=
  (A.aligned (rep i) (rep j)).symm.trans (s.coordinates _ _)

theorem Simple.small (s : A.Simple u S)
    (rep : ∀ i, A.B (combine S (c i)) = A.B (atom i)) (i : I) {q : Axis I}
    (hq : q ∈ A.axes S) : -1 ≤ coordinate (c i) q ∧ coordinate (c i) q ≤ 1 := by
  have le := single_le_sum (f := fun t => coordinate (c i) t * coordinate (c i) t)
    (fun _ _ => mul_self_nonneg _) hq
  rw [← s.dot rep, A.diag] at le
  constructor <;> by_contra! bad <;> nlinarith

omit [Nonempty I] in
private theorem cannot_double (s : A.Simple u S) (f : V I → ℤ)
    (h : ∀ x ∈ S, (2 : ℤ) ∣ f x) (four : A.B (combine S f) (combine S f) = 4) : False := by
  let g := fun x => f x / 2
  have eq : combine S f = (2 : ℤ) • combine S g := by
    rw [combine, combine, smul_sum]
    apply sum_congr rfl
    intro x hx
    rw [smul_smul, show 2 * g x = f x from Int.mul_ediv_cancel' (h x hx)]
  rw [eq] at four
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul] at four
  obtain ⟨v, hv⟩ := s.even (Subset.refl _) g
  omega

omit [Nonempty I] in
private theorem one_jump (T : Finset (Axis I)) {q : Axis I} (hq : q ∈ T)
    (d : Axis I → ℤ) (jump : d q = 2 ∨ d q = -2)
    (low : (∑ t ∈ T, d t * d t) ≤ 4) :
    (∑ t ∈ T, d t * d t) = 4 ∧ ∀ t ∈ T, (2 : ℤ) ∣ d t := by
  have count : d q * d q = 4 := by rcases jump with h | h <;> rw [h] <;> decide
  rw [← sum_erase_add _ _ hq, count] at low ⊢
  have pos : 0 ≤ ∑ t ∈ T.erase q, d t * d t := sum_nonneg fun _ _ => mul_self_nonneg _
  refine ⟨by omega, fun t ht => ?_⟩
  by_cases eq : t = q
  · subst t; omega
  have le := single_le_sum (f := fun r => d r * d r) (fun _ _ => mul_self_nonneg _)
    (show t ∈ T.erase q from mem_erase.mpr ⟨eq, ht⟩)
  have zero : d t * d t = 0 := le_antisymm (by omega) (mul_self_nonneg _)
  rw [mul_self_eq_zero.mp zero]
  exact dvd_zero _

theorem Simple.sign (s : A.Simple u S)
    (rep : ∀ i, A.B (combine S (c i)) = A.B (atom i)) (i j : I) {q : Axis I}
    (hq : q ∈ A.axes S) (hi : coordinate (c i) q ≠ 0)
    (hj : coordinate (c j) q ≠ 0) : coordinate (c i) q = coordinate (c j) q := by
  by_contra diff
  let f := c i - c j
  have jump : coordinate f q = 2 ∨ coordinate f q = -2 := by
    have := s.small rep i hq
    have := s.small rep j hq
    rw [coordinate_sub]
    omega
  have eq : combine S f = combine S (c i) - combine S (c j) := by
    simp only [f, combine, Pi.sub_apply, sub_smul, sum_sub_distrib]
  have ne : i ≠ j := by rintro rfl; contradiction
  have bound : A.B (combine S f) (combine S f) ≤ 4 := by
    rw [eq, A.norm_sub, A.aligned (rep i) (rep i), A.aligned (rep j) (rep j),
      A.aligned (rep i) (rep j), A.diag, A.diag]
    have off := A.off i j ne
    omega
  rw [s.coordinates] at bound
  obtain ⟨four, even⟩ := one_jump _ hq _ jump bound
  exact cannot_double s f (s.coordinate_divides even) ((s.coordinates f f).trans four)

end Data

end ConductorDescent.Interval.Gram
