module

public import BHP3StackRead

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset

public section

/- The four rational coefficients are the differences from the
last bin. In particular the fifth coefficient is NOT dropped. -/
namespace BHP3Rect.Stack

/-- The four residue labels compared with the reference residue four. -/
abbrev Cut := {a : F // a ≠ 4}

/-- Difference of the two point indicators at the selected label and at four. -/
def digit (a : Cut) (t : F) : ℚ :=
  (if t = a.val then 1 else 0) - (if t = 4 then 1 else 0)

variable {I : Type} [Fintype I]

/-- Sum of the entries whose exponent label equals `t`. -/
@[expose] noncomputable def bucket (s : I → F) (x : I → ℂ) (t : F) : ℂ :=
  ∑ j : I, if s j = t then x j else 0

/-- Character-weighted sum with frequency multiplier `u`. -/
@[expose] noncomputable def signal (χ : Phase ℂ) (s : I → F) (x : I → ℂ) (u : F) : ℂ :=
  ∑ j : I, χ.val (u * s j) * x j

theorem digit_read (A : I → I → F) (x : I × I → ℂ) (a : Cut) (i k : I) :
    checkRow (fun t => Rat.castHom ℂ (digit a t)) A x i k =
      bucket (fun j => A i j - A k j) (fun j => x (i,j) - x (k,j)) a.val -
      bucket (fun j => A i j - A k j) (fun j => x (i,j) - x (k,j)) 4 := by
  rw [checkRow,bucket,bucket,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  simp only [digit,map_sub,apply_ite (Rat.castHom ℂ),map_one,map_zero,sub_mul,
    ite_mul,one_mul,zero_mul]

theorem bucket_expand (χ : Phase ℂ) (s : I → F) (x : I → ℂ) (u : F) :
    signal χ s x u = ∑ t : F, χ.val (u*t) * bucket s x t := by
  simp only [bucket,Finset.mul_sum]
  rw [Finset.sum_comm,signal]
  apply Finset.sum_congr rfl
  intro j _
  simp [mul_ite]

end BHP3Rect.Stack
