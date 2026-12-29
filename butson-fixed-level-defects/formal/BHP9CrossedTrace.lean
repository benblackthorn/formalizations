module

public import BHP9AutomaticMinus
public import Mathlib.Data.Fintype.Prod

import Mathlib.Basic.Complex.BigOperators
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset

public section

/- Actual crossed, ordered entries.  No choice of an unordered square,
   and no rank or negativity input in the trace calculation. -/
namespace BHP9.Packing.AutomaticMinus

open Matrix
open scoped Matrix ComplexConjugate

variable {I : Type} [Fintype I] [DecidableEq I]

/-- Crossed rectangle formula for the order-six Berezin matrix with factor six cleared. -/
@[expose] def Crossed (H : Matrix I I ℂ) (U : Matrix (I × I) (I × I) ℂ) : Prop :=
  ∀ i j k l : I, 6 * U (i,j) (k,l) =
    H i l * conj (H k l) * H k j * conj (H i j)

private theorem scaled (a b : ℂ) : 36 * (a*b) = (6*a)*(6*b) := by ring

omit [DecidableEq I] in
private theorem factor (c : ℂ) (f g : I → ℂ) :
    (∑ k : I, ∑ l : I, c * f k * g l) =
      c * (∑ k : I, f k) * (∑ l : I, g l) := by
  calc
    _ = ∑ k : I, c * f k * (∑ l : I, g l) := by
      apply Finset.sum_congr rfl
      intro k _
      rw [Finset.mul_sum]
    _ = _ := by rw [← Finset.sum_mul, ← Finset.mul_sum]

private theorem gram (six : Fintype.card I = 6) (A : I → I → ℂ)
    (flat : ∀ i j, A i j * conj (A i j) = 1)
    (off : ∀ i k, i ≠ k → (∑ l : I, A i l * conj (A k l)) = 0)
    (i k : I) :
    (∑ l : I, A i l * conj (A k l)) = if i = k then 6 else 0 := by
  by_cases e : i = k
  · subst k
    simp [flat, six]
  · rw [off i k e, ite_eq_right e]

theorem crossed_unitary (H : Matrix I I ℂ) (U : Matrix (I × I) (I × I) ℂ)
    (six : Fintype.card I = 6) (entry : Crossed H U)
    (flat : ∀ i j, H i j * conj (H i j) = 1)
    (row : ∀ i k, i ≠ k → (∑ l : I, H i l * conj (H k l)) = 0)
    (col : ∀ j l, j ≠ l → (∑ k : I, H k j * conj (H k l)) = 0) :
    Uᴴ * U = 1 ∧ U * Uᴴ = 1 := by
  have symmU (a b : I × I) : U a b = U b a := by
    obtain ⟨i,j⟩ := a
    obtain ⟨k,l⟩ := b
    apply mul_left_cancel₀ (show (6:ℂ) ≠ 0 by norm_num)
    rw [entry i j k l, entry k l i j]
    ring
  have conjugate (p q k l : I) : 6 * conj (U (p,q) (k,l)) =
      conj (H p l) * H k l * conj (H k q) * H p q := by
    simpa only [map_mul, Complex.conj_ofNat, starRingEnd_self_apply] using
      congrArg (fun a : ℂ => conj a) (entry p q k l)
  have term (i j p q k l : I) :
      36 * (U (i,j) (k,l) * conj (U (p,q) (k,l))) =
        (conj (H i j) * H p q) * (H k j * conj (H k q)) * (H i l * conj (H p l)) := by
    rw [scaled, entry i j k l, conjugate]
    calc
      _ = (H k l * conj (H k l)) *
          ((conj (H i j) * H p q) * (H k j * conj (H k q)) *
            (H i l * conj (H p l))) := by ring
      _ = _ := by rw [flat, one_mul]
  have right : U * Uᴴ = 1 := by
    apply Matrix.ext
    rintro ⟨i,j⟩ ⟨p,q⟩
    apply mul_left_cancel₀ (show (36:ℂ) ≠ 0 by norm_num)
    simp only [Matrix.mul_apply, Matrix.one_apply, Fintype.sum_prod_type,
      Matrix.conjTranspose_apply, Complex.star_def, Finset.mul_sum, term]
    rw [factor (conj (H i j) * H p q) (fun k => H k j * conj (H k q))
      (fun l => H i l * conj (H p l))]
    rw [gram six (fun x y => H y x) (fun x y => flat y x) col j q,
      gram six (fun x y => H x y) flat row i p]
    by_cases hi : i = p
    · subst p
      by_cases hj : j = q
      · subst q
        rw [mul_comm (conj (H i j)) (H i j), flat]
        norm_num
      · simp [hj]
    · simp [hi]
  refine ⟨?_, right⟩
  apply Matrix.ext
  intro a b
  have z := congrArg (fun A : Matrix (I × I) (I × I) ℂ => A b a) right
  change (U * Uᴴ) b a = (1 : Matrix (I × I) (I × I) ℂ) b a at z
  rw [Matrix.mul_apply, Matrix.one_apply] at z ⊢
  calc
    _ = ∑ k, U b k * (Uᴴ) k a := by
      apply Finset.sum_congr rfl
      intro k _
      rw [Matrix.conjTranspose_apply, Matrix.conjTranspose_apply, symmU k a,
        symmU k b, mul_comm]
    _ = _ := by
      rw [z]
      by_cases h : a = b
      · subst b
        rfl
      · rw [ite_eq_right (Ne.symm h), ite_eq_right h]

theorem crossed_trace (H : Matrix I I ℂ) (U : Matrix (I × I) (I × I) ℂ)
    (entry : Crossed H U) :
    36 * (U^2).trace.re =
      ∑ i : I, ∑ k : I, Complex.normSq (∑ j : I, (H i j * conj (H k j))^2) := by
  have cell (i j k l : I) :
      36 * (U (i,j) (k,l) * U (k,l) (i,j)) =
        conj ((H i j * conj (H k j))^2) * (H i l * conj (H k l))^2 := by
    rw [scaled, entry i j k l, entry k l i j, map_pow, map_mul, starRingEnd_self_apply]
    ring
  have tr : (36:ℂ) * (U^2).trace =
      ∑ i : I, ∑ k : I, (Complex.normSq (∑ j : I, (H i j * conj (H k j))^2) : ℂ) := by
    simp only [pow_two, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
      Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Complex.normSq_eq_conj_mul_self, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    simpa only [pow_two] using cell i j k l
  have scalar (v : ℂ) : ((36:ℂ) * v).re = 36 * v.re := by
    rw [← Complex.ofReal_ofNat 36, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
  simpa only [scalar, Complex.re_sum, Complex.ofReal_re] using congrArg Complex.re tr

theorem crossed_hit (H : Matrix I I ℂ) (U : Matrix (I × I) (I × I) ℂ) (t : ℝ)
    (six : Fintype.card I = 6) (entry : Crossed H U)
    (flat : ∀ i j, H i j * conj (H i j) = 1)
    (row : ∀ i k, i ≠ k → (∑ l : I, H i l * conj (H k l)) = 0)
    (col : ∀ j l, j ≠ l → (∑ k : I, H k j * conj (H k l)) = 0)
    (ht : t ≠ 2) (tr : (U^4).trace = 30 + 3 * (t : ℂ))
    (bound : (∑ i : I, ∑ k : I,
       Complex.normSq (∑ j : I, (H i j * conj (H k j))^2)) ≤ 816) :
    ∃ i j : I × I, MinusGate.test U t i j ≠ 0 := by
  obtain ⟨left, right⟩ := crossed_unitary H U six entry flat row col
  have card : Fintype.card (I × I) = 36 := by rw [Fintype.card_prod, six]
  apply hit U t card ht left right tr
  rw [← crossed_trace H U entry] at bound
  linarith

end BHP9.Packing.AutomaticMinus
