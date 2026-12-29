module

public import BHP3SquareFixed
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset

public section

/- Row and column probes for the ordinary square before the mirror.
These use one u in BOTH factors and do not require testing a minor. -/
namespace BHP3Rect.Rows
open Gauss Transport Full Paired Square

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Row and column summation identities fixing the two types of gauge velocities. -/
structure Balance (χ : Phase ℂ) (A : I → I → F) (u : F) : Prop where
  /-- Summing over the second input coordinate selects the specified row. -/
  row (i j k : I) : (∑ t : I, operator χ A u (i,j) (k,t)) = if i = k then 1 else 0
  /-- Summing over the first input coordinate selects the specified column. -/
  col (i j l : I) : (∑ s : I, operator χ A u (i,j) (s,l)) = if j = l then 1 else 0

variable (ζ : ℂ) (hζ : IsPrimitiveRoot ζ 5) {u : F}

theorem seed_balance (hu : u ≠ 0) : Balance (phase ζ hζ) cell u := by
  constructor
  · intro i j k
    rw [original_eq]
    exact vertical ζ hζ hu i j k
  · intro i j l
    rw [original_eq]
    exact horizontal ζ hζ hu i j l

theorem product_entry (u : F) (i r j s k t l p : Axis) :
    operator (phase ζ hζ) ordinary u ((i,r),(j,s)) ((k,t),(l,p)) =
      original ζ hζ u (i,j) (k,l) * original ζ hζ u (r,s) (t,p) := by
  have e : u * Square.rectangle ordinary ((i,r),(j,s)) ((k,t),(l,p)) =
      u * rect (i,j) (k,l) + u * rect (r,s) (t,p) := by
    rw [← seed_rectangle (i,j) (k,l),← seed_rectangle (r,s) (t,p)]
    simp only [Square.rectangle,ordinary]
    ring1
  have hn : ((Fintype.card Site : ℂ))⁻¹ = (10 : ℂ)⁻¹ * (10 : ℂ)⁻¹ := by
    rw [show Fintype.card Site = 100 by decide,Nat.cast_ofNat,
      show (100 : ℂ) = 10*10 by ring1,mul_inv_rev]
  have ha : ((Fintype.card Axis : ℂ))⁻¹ = (10 : ℂ)⁻¹ := by
    rw [show Fintype.card Axis = 10 by decide,Nat.cast_ofNat]
  simp only [← original_eq ζ hζ,operator,Matrix.of_apply,hn,ha,e,
    (phase ζ hζ).add,seed_rectangle]
  exact (mul_mul_mul_comm _ _ _ _).symm

theorem square_balance (hu : u ≠ 0) : Balance (phase ζ hζ) ordinary u := by
  constructor
  · rintro ⟨i,r⟩ ⟨j,s⟩ ⟨k,t⟩
    rw [Fintype.sum_prod_type]
    simp only [product_entry,← Finset.mul_sum,← Finset.sum_mul,vertical ζ hζ hu]
    by_cases hi : i = k <;> by_cases hr : r = t <;> simp [hi,hr]
  · rintro ⟨i,r⟩ ⟨j,s⟩ ⟨l,p⟩
    rw [Fintype.sum_prod_type]
    simp only [product_entry,← Finset.mul_sum,← Finset.sum_mul,horizontal ζ hζ hu]
    by_cases hj : j = l <;> by_cases hs : s = p <;> simp [hj,hs]

end BHP3Rect.Rows
