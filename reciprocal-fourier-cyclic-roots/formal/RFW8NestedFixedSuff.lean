module

public import RFW8NestedAnalyticBorder
import Mathlib.Data.Fin.VecNotation

public section

open Legendre.Kary.Signed.C22PrimeNewton renaming F → K

noncomputable section
namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.OneRepeat

open RF.CyclicRootRoles.At22.OneRepeatCircular
  (Terms evalTerms detTerms det_zero_iff constantBuckets)
open RF.Central11.CoefficientSaturation (character character_pair)
open scoped BigOperators

/-- Independent reflected row and column order transport. The last
column remains the actual appended exclusive key. -/
private def w8LastPerm (τ : Equiv.Perm (Fin 4)) : Equiv.Perm (Fin 5) where
  toFun := Fin.lastCases (Fin.last 4) (fun i => (τ i).castSucc)
  invFun := Fin.lastCases (Fin.last 4) (fun i => (τ.symm i).castSucc)
  left_inv i := by
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp only [Fin.lastCases_last]
    · simp
  right_inv i := by
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp only [Fin.lastCases_last]
    · simp

private theorem w8_minor_relabel (w : ℂ) (z : Fin 5 → K) (a : Fin 4 → K)
    (v : K) (σ : Equiv.Perm (Fin 5)) (τ : Equiv.Perm (Fin 4)) :
    w8NestedMinor w (fun i => z (σ i)) (fun i => a (τ i)) v =
      ((Equiv.Perm.sign σ : ℤ) : ℂ)*
        (((Equiv.Perm.sign (w8LastPerm τ) : ℤ) : ℂ)*w8NestedMinor w z a v) := by
  simp only [w8_nested_minor_literal]
  let B : Matrix (Fin 5) (Fin 5) ℂ := fun i j =>
    character w 1 (z i*Fin.lastCases v a j)
  have e : (fun i j : Fin 5 => character w 1
      (z (σ i)*Fin.lastCases v (fun i => a (τ i)) j)) =
      (B.submatrix id (w8LastPerm τ)).submatrix σ id := by
    ext i j
    refine Fin.lastCases ?_ (fun k => ?_) j
    · rfl
    · change _ = B (σ i) (w8LastPerm τ k.castSucc)
      simp only [B,w8LastPerm,Equiv.coe_fn_mk,Fin.lastCases_castSucc]
  rw [e,Matrix.det_permute,Matrix.det_permute']

/-- Exact zero is invariant under separate ordering of both lists. -/
theorem w8_nested_relabel_zero (w : ℂ) (h : K) (z : Fin 5 → K) (a : Fin 4 → K)
    (σ : Equiv.Perm (Fin 5)) (τ : Equiv.Perm (Fin 4))
    (zero : w8NestedAnalyticSum w h z a=0) :
    w8NestedAnalyticSum w h (fun i => z (σ i)) (fun i => a (τ i))=0 := by
  unfold w8NestedAnalyticSum at zero ⊢
  rw [w8_minor_relabel,w8_minor_relabel]
  let c : ℂ := ((Equiv.Perm.sign σ : ℤ) : ℂ)*
    ((Equiv.Perm.sign (w8LastPerm τ) : ℤ) : ℂ)
  calc
    _ = c*(w8NestedSine w (-1-h)*w8NestedMinor w z a (-1)+
      w8NestedSine w (1-h)*w8NestedMinor w z a 1) := by dsimp [c]; ring
    _ = 0 := by rw [zero,mul_zero]

private theorem w8_character_neg {w : ℂ} (hw : IsPrimitiveRoot w 11) (x : K) :
    character w 1 (-x) = (starRingEnd ℂ) (character w 1 x) := by
  have h := character_pair hw 1 0 x
  simpa [character] using h.symm

theorem w8_nested_sine_neg (w : ℂ) (x : K) :
    w8NestedSine w (-x) = -w8NestedSine w x := by
  simp [w8NestedSine]

private theorem w8_nested_sine_conj {w : ℂ} (hw : IsPrimitiveRoot w 11) (x : K) :
    (starRingEnd ℂ) (w8NestedSine w x) = -w8NestedSine w x := by
  unfold w8NestedSine
  rw [map_sub,← w8_character_neg hw,← w8_character_neg hw,neg_neg]
  ring

private theorem w8_row_minor_reflect {w : ℂ} (hw : IsPrimitiveRoot w 11)
    (z : Fin 5 → K) (a : Fin 4 → K) (v : K) :
    w8NestedMinor w (fun i => -z i) a v =
      (starRingEnd ℂ) (w8NestedMinor w z a v) := by
  simp only [w8_nested_minor_literal]
  erw [RingHom.map_det]
  apply congrArg Matrix.det
  ext i j
  change character w 1 ((-z i)*Fin.lastCases v a j) = _
  rw [neg_mul,w8_character_neg hw]; rfl

private theorem w8_col_minor_reflect {w : ℂ} (hw : IsPrimitiveRoot w 11)
    (z : Fin 5 → K) (a : Fin 4 → K) (v : K) :
    w8NestedMinor w z (fun i => -a i) (-v) =
      (starRingEnd ℂ) (w8NestedMinor w z a v) := by
  simp only [w8_nested_minor_literal]
  erw [RingHom.map_det,RingHom.mapMatrix_apply]
  apply congrArg Matrix.det
  ext i j
  refine Fin.lastCases ?_ (fun k => ?_) j
  · change character w 1 (z i*(-v)) = _
    rw [mul_neg,w8_character_neg hw]; rfl
  · change _ = (starRingEnd ℂ) (character w 1 (z i * Fin.lastCases v a k.castSucc))
    simp only [Fin.lastCases_castSucc,mul_neg,w8_character_neg hw]

theorem w8_nested_row_reflect_zero {w : ℂ} (hw : IsPrimitiveRoot w 11)
    (h : K) (z : Fin 5 → K) (a : Fin 4 → K)
    (zero : w8NestedAnalyticSum w h z a=0) :
    w8NestedAnalyticSum w h (fun i => -z i) a=0 := by
  have conj := congrArg (starRingEnd ℂ) zero
  unfold w8NestedAnalyticSum at conj ⊢
  simp only [map_zero,map_add,map_mul,w8_nested_sine_conj hw] at conj
  simp only [w8_row_minor_reflect hw]
  linear_combination -conj

theorem w8_nested_col_reflect_zero {w : ℂ} (hw : IsPrimitiveRoot w 11)
    (h : K) (z : Fin 5 → K) (a : Fin 4 → K)
    (zero : w8NestedAnalyticSum w h z a=0) :
    w8NestedAnalyticSum w (-h) z (fun i => -a i)=0 := by
  have conj := congrArg (starRingEnd ℂ) zero
  unfold w8NestedAnalyticSum at conj ⊢
  simp only [map_zero,map_add,map_mul,w8_nested_sine_conj hw] at conj
  rw [show (-1 : K)-(-h)= -(1-h) by ring,
    show (1 : K)-(-h)= -(-1-h) by ring,w8_nested_sine_neg,w8_nested_sine_neg]
  have a₁ := w8_col_minor_reflect hw z a 1
  have a₀ := w8_col_minor_reflect hw z a (-1)
  rw [neg_neg] at a₀
  rw [a₁,a₀]
  linear_combination conj

/-- Only the eleven analytically forced residual representatives.
Every other accepted nested chart is covered by a universal symmetric
or progression identity, or an independent reflection. -/
@[expose] def w8NestedFixedRows (i : Fin 11) : Fin 5 → K :=
  (![![0,2,5,7,8],
    ![2,3,4,5,8],
    ![2,3,4,6,7],
    ![0,2,3,8,9],
    ![0,2,5,6,9],
    ![0,2,5,6,9],
    ![0,3,5,6,8],
    ![0,3,5,6,8],
    ![0,4,5,6,7],
    ![0,4,5,6,7],
    ![2,3,4,6,7]] : Fin 11 → Fin 5 → K) i

/-- Four column labels for each fixed nested minor. -/
@[expose] def w8NestedFixedCols (i : Fin 11) : Fin 4 → K :=
  (![![2,5,6,9],
    ![2,5,6,9],
    ![2,5,6,9],
    ![0,2,5,7],
    ![0,2,4,8],
    ![4,5,8,9],
    ![0,3,5,7],
    ![5,6,7,9],
    ![0,6,8,9],
    ![2,3,4,6],
    ![0,2,5,8]] : Fin 11 → Fin 4 → K) i

/-- Centre residue for each of the eleven fixed cases. -/
@[expose] def w8NestedFixedCenter (i : Fin 11) : K := ![0,0,0,3,5,3,2,8,4,5,4] i

private theorem w8_fixed_0_integer_zero :
    constantBuckets (detTerms 5 (nestedCircularBorder (w8NestedFixedCenter 0)
      (w8NestedFixedRows 0) (w8NestedFixedCols 0))) := by
  unfold constantBuckets
  intro j
  fin_cases j <;> decide +kernel

private theorem w8_fixed_1_integer_zero :
    constantBuckets (detTerms 5 (nestedCircularBorder (w8NestedFixedCenter 1)
      (w8NestedFixedRows 1) (w8NestedFixedCols 1))) := by
  unfold constantBuckets
  intro j
  fin_cases j <;> decide +kernel

private theorem w8_fixed_2_integer_zero :
    constantBuckets (detTerms 5 (nestedCircularBorder (w8NestedFixedCenter 2)
      (w8NestedFixedRows 2) (w8NestedFixedCols 2))) := by
  unfold constantBuckets
  intro j
  fin_cases j <;> decide +kernel

private theorem w8_fixed_3_integer_zero :
    constantBuckets (detTerms 5 (nestedCircularBorder (w8NestedFixedCenter 3)
      (w8NestedFixedRows 3) (w8NestedFixedCols 3))) := by
  unfold constantBuckets
  intro j
  fin_cases j <;> decide +kernel

private theorem w8_fixed_4_integer_zero :
    constantBuckets (detTerms 5 (nestedCircularBorder (w8NestedFixedCenter 4)
      (w8NestedFixedRows 4) (w8NestedFixedCols 4))) := by
  unfold constantBuckets
  intro j
  fin_cases j <;> decide +kernel

private theorem w8_fixed_5_integer_zero :
    constantBuckets (detTerms 5 (nestedCircularBorder (w8NestedFixedCenter 5)
      (w8NestedFixedRows 5) (w8NestedFixedCols 5))) := by
  unfold constantBuckets
  intro j
  fin_cases j <;> decide +kernel

private theorem w8_fixed_6_integer_zero :
    constantBuckets (detTerms 5 (nestedCircularBorder (w8NestedFixedCenter 6)
      (w8NestedFixedRows 6) (w8NestedFixedCols 6))) := by
  unfold constantBuckets
  intro j
  fin_cases j <;> decide +kernel

private theorem w8_fixed_7_integer_zero :
    constantBuckets (detTerms 5 (nestedCircularBorder (w8NestedFixedCenter 7)
      (w8NestedFixedRows 7) (w8NestedFixedCols 7))) := by
  unfold constantBuckets
  intro j
  fin_cases j <;> decide +kernel

private theorem w8_fixed_8_integer_zero :
    constantBuckets (detTerms 5 (nestedCircularBorder (w8NestedFixedCenter 8)
      (w8NestedFixedRows 8) (w8NestedFixedCols 8))) := by
  unfold constantBuckets
  intro j
  fin_cases j <;> decide +kernel

private theorem w8_fixed_9_integer_zero :
    constantBuckets (detTerms 5 (nestedCircularBorder (w8NestedFixedCenter 9)
      (w8NestedFixedRows 9) (w8NestedFixedCols 9))) := by
  unfold constantBuckets
  intro j
  fin_cases j <;> decide +kernel

private theorem w8_fixed_10_integer_zero :
    constantBuckets (detTerms 5 (nestedCircularBorder (w8NestedFixedCenter 10)
      (w8NestedFixedRows 10) (w8NestedFixedCols 10))) := by
  unfold constantBuckets
  intro j
  fin_cases j <;> decide +kernel

/-- Exact signed integer Laurent coefficient identities of the eleven
fixed representative determinants. No chart search or evaluated rank.
Each finite proof concerns just one of the analytically forced identities. -/
theorem w8_nested_fixed_integer_zero (i : Fin 11) :
    constantBuckets (detTerms 5 (nestedCircularBorder (w8NestedFixedCenter i)
      (w8NestedFixedRows i) (w8NestedFixedCols i))) := by
  fin_cases i
  · exact w8_fixed_0_integer_zero
  · exact w8_fixed_1_integer_zero
  · exact w8_fixed_2_integer_zero
  · exact w8_fixed_3_integer_zero
  · exact w8_fixed_4_integer_zero
  · exact w8_fixed_5_integer_zero
  · exact w8_fixed_6_integer_zero
  · exact w8_fixed_7_integer_zero
  · exact w8_fixed_8_integer_zero
  · exact w8_fixed_9_integer_zero
  · exact w8_fixed_10_integer_zero

theorem w8_nested_fixed_analytic_zero {w : ℂ} (hw : IsPrimitiveRoot w 11)
    (i : Fin 11) :
    w8NestedAnalyticSum w (w8NestedFixedCenter i)
      (w8NestedFixedRows i) (w8NestedFixedCols i)=0 := by
  have dz := (det_zero_iff hw 5 _).mpr (w8_nested_fixed_integer_zero i)
  rw [nested_border_det_read hw] at dz
  have wn : w≠0 := by
    intro e
    have hp := hw.pow_eq_one
    rw [e] at hp
    norm_num at hp
  have phase : (2:ℂ)*character w 1 (200:K)≠0 := by
    apply mul_ne_zero (by norm_num)
    unfold character
    exact pow_ne_zero _ (pow_ne_zero _ wn)
  exact (mul_eq_zero.mp dz).resolve_left phase

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.OneRepeat
end
