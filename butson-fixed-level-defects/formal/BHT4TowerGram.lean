module

public import BHT4TowerLevel

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset

public section

/- Every product and sum here ranges over the same labelled coordinates.
   The finite product of row indicators is the single Word indicator. -/
namespace BHT4Block.Tower

open BHP3Rect BHP3Rect.Level
open scoped ComplexConjugate

theorem word_factor {r : ℕ} (f : Fin r → Gauss.Axis → ℂ) :
    (∑ t : Word r, ∏ k : Fin r, f k (t k)) =
      ∏ k : Fin r, ∑ j : Gauss.Axis, f k j :=
  (Fintype.prod_sum (κ := fun _ : Fin r => Gauss.Axis) f).symm

theorem word_delta {r : ℕ} (x y : Word r) (z : ℂ) :
    (∏ k : Fin r, if x k = y k then z else 0) =
      if x = y then z^r else 0 := by
  by_cases h : x = y
  · subst y
    simp
  rw [ite_eq_right h]
  have bad : ∃ k, x k ≠ y k := by
    by_contra no
    apply h
    funext k
    by_contra hk
    exact no ⟨k,hk⟩
  obtain ⟨k,hk⟩ := bad
  exact Finset.prod_eq_zero (Finset.mem_univ k) (ite_eq_right hk)

variable (ζ : ℂ) (hζ : IsPrimitiveRoot ζ 5)

private theorem pair {r : ℕ} (x y t : Word r) :
    matrix ζ hζ r x t * conj (matrix ζ hζ r y t) =
      ∏ k, seed ζ hζ (x k) (t k) * conj (seed ζ hζ (y k) (t k)) := by
  change (∏ k, seed ζ hζ (x k) (t k)) * conj (∏ k, seed ζ hζ (y k) (t k)) = _
  rw [map_prod, Finset.prod_mul_distrib]

theorem hadamard (r : ℕ) : BH5 (matrix ζ hζ r) := by
  obtain ⟨unit,orth,_⟩ := (seed_result ζ hζ).1
  refine ⟨?_,?_,fifth ζ hζ r⟩
  · intro x t
    rw [pair ζ hζ]
    exact Finset.prod_eq_one fun k _ => unit (x k) (t k)
  intro x y
  let f : Fin r → Gauss.Axis → ℂ :=
    fun k j => seed ζ hζ (x k) j * conj (seed ζ hζ (y k) j)
  calc
    _ = ∑ t : Word r, ∏ k, f k (t k) :=
      Finset.sum_congr rfl fun t _ => pair ζ hζ x y t
    _ = ∏ k, ∑ j, f k j := word_factor f
    _ = ∏ k, if x k = y k then (Fintype.card Gauss.Axis : ℂ) else 0 :=
      Finset.prod_congr rfl fun k _ => orth (x k) (y k)
    _ = _ := by
      have card : (Fintype.card (Word r) : ℂ) = (Fintype.card Gauss.Axis : ℂ)^r := by
        unfold Word
        rw [Fintype.card_fun,Fintype.card_fin,Nat.cast_pow]
      rw [word_delta, card]

end BHT4Block.Tower
