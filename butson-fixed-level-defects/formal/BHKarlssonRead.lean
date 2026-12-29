module

public import BHKarlssonSeed

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

public section

noncomputable section

namespace BHKarlsson

open BHPrintedPair.P8 (base positive table)
open scoped ComplexConjugate

/-- Eight roots, with the sign of √2 following the block ordering. -/
@[expose] def oct (r : ℝ) (j : Fin 8) : ℂ :=
  ![1,-anchor r,Complex.I,conj (anchor r),-1,anchor r,-Complex.I,-conj (anchor r)] j

private theorem actual_oct (j : Fin 8) : positive 8 ^ j.val = oct (Real.sqrt 2) j := by
  let w := anchor (Real.sqrt 2)
  have e : positive 8 = -w := by
    have exp : positive 8 = Complex.exp (((Real.pi / 4 : ℝ) : ℂ) * Complex.I) := by
      unfold positive
      congr 1
      push_cast
      ring
    rw [exp]
    apply Complex.ext
    · rw [Complex.exp_ofReal_mul_I_re, Real.cos_pi_div_four, Complex.neg_re]
      simp [w, anchor]
      ring
    · rw [Complex.exp_ofReal_mul_I_im, Real.sin_pi_div_four, Complex.neg_im]
      simp [w, anchor]
      ring
  have h : positive 8 ^ 2 = Complex.I := by
    rw [e, neg_sq]
    exact anchor_sq (Real.sq_sqrt (by norm_num))
  have h3 : positive 8 ^ 3 = conj w := by
    rw [pow_succ, h, e]
    apply Complex.ext <;> simp [w, anchor, Complex.mul_re, Complex.mul_im]
  have h4 : positive 8 ^ 4 = -1 := by
    rw [show 4 = 2 * 2 by rfl, pow_mul, h, Complex.I_sq]
  have h5 : positive 8 ^ 5 = w := by rw [pow_succ, h4, neg_one_mul, e, neg_neg]
  have h6 : positive 8 ^ 6 = -Complex.I := by
    rw [show 6 = 4 + 2 by rfl, pow_add, h4, h, neg_one_mul]
  have h7 : positive 8 ^ 7 = -conj w := by
    rw [show 7 = 4 + 3 by rfl, pow_add, h4, h3, neg_one_mul]
  fin_cases j
  · rfl
  · exact (pow_one _).trans e
  · exact h
  · exact h3
  · exact h4
  · exact h5
  · exact h6
  · exact h7

private def twisted (c : Bool) (t : Fin 8) : Fin 8 :=
  if c then ![0,5,2,7,4,1,6,3] t else t

private theorem twist (c : Bool) (t : Fin 8) :
    oct (Real.sqrt 2) (twisted c t) = oct (pole c) t := by
  cases c
  · rfl
  · have e (r : ℝ) : anchor (-r) = -anchor r := by
      apply Complex.ext <;> simp [anchor] <;> ring
    fin_cases t <;> simp [oct, pole, twisted, e]

/-- In both orders this exponent table is the same after the twist ζ ↦ ζ⁵. -/
@[expose] def label (u v : Fin 3) (i j : Fin 2) : Fin 8 :=
  table (rowOrder false (slot u i)) (colOrder false (slot v j))

theorem tile_base (c : Bool) (u v : Fin 3) (i j : Fin 2) :
    tile c base u v i j = oct (pole c) (label u v i j) := by
  have e : ∀ d a b l k, (table (rowOrder d (slot a l)) (colOrder d (slot b k))).val =
      (twisted d (label a b l k)).val := by decide +kernel
  let t : Fin 8 := table (rowOrder c (slot u i)) (colOrder c (slot v j))
  change positive 8 ^ t.val = _
  rw [actual_oct, show t = twisted c (label u v i j) from Fin.ext (e c u v i j), twist]

end BHKarlsson
end
