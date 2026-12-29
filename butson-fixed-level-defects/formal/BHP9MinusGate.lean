module

public import BHP9FifthTransport
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

import BHP9QuarterMinus
import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic.Abel

public section

/- One entry of the ordered annihilated matrix suffices for the minus test. -/
noncomputable section
namespace BHP9.Packing.MinusGate

open Butson.SheetMeasure.Physical (Balanced)
open Butson.TensorScale.Literal.Bridge (letters)

variable {J : Type} [Fintype J] [DecidableEq J]

/-- Polynomial in the generator whose nonzero columns detect eigenvalue minus one of its square. -/
@[expose] def test (U : Matrix J J ℂ) (t : ℝ) : Matrix J J ℂ :=
  (U^2 - 1) * (U^8 - (t : ℂ) • (U^4) + 1)

theorem killed {U : Matrix J J ℂ} {t : ℝ} (s : Spectral (U^4) t) :
    (U^2 + 1) * test U t = 0 := by
  have e : (U^2 + 1) * (U^2 - 1) = U^4 - 1 := by
    rw [add_mul, one_mul, mul_sub, mul_one, show U^2 * U^2 = U^4 from (pow_add U 2 2).symm]
    abel
  rw [test, ← mul_assoc, e, show U^8 = (U^4)^2 from pow_mul U 4 2]
  exact s.annihilate

theorem from_entry {U : Matrix J J ℂ} {t : ℝ} (s : Spectral (U^4) t)
    (i j : J) (live : test U t i j ≠ 0) : (U^2 + 1).det = 0 := by
  have col : (test U t).col j ≠ 0 := fun h => live (congrFun h i)
  have e := congrArg (fun A : Matrix J J ℂ => A.mulVec (Pi.single j 1)) (killed s)
  change ((U^2 + 1) * test U t).mulVec (Pi.single j 1) =
    (0 : Matrix J J ℂ).mulVec (Pi.single j 1) at e
  rw [← Matrix.mulVec_mulVec, Matrix.zero_mulVec, Matrix.mulVec_single_one,
    Matrix.add_mulVec, Matrix.one_mulVec] at e
  apply (Quarter.minus_iff U).mpr
  refine ⟨_, col, ?_⟩
  calc
    _ = (U^2).mulVec ((test U t).col j) + (test U t).col j - (test U t).col j := by abel
    _ = _ := by rw [e, zero_sub]

omit [Fintype J] [DecidableEq J] in
theorem nonzero_iff (Z : Matrix J J ℂ) : Z ≠ 0 ↔ ∃ i j, Z i j ≠ 0 := by
  constructor
  · intro h
    by_contra hn
    apply h
    apply Matrix.ext
    intro i j
    change Z i j = 0
    by_contra e
    exact hn ⟨i, j, e⟩
  · rintro ⟨i, j, h⟩ e
    exact h (congrArg (fun A : Matrix J J ℂ => A i j) e)

theorem iff_test {U : Matrix J J ℂ} {t : ℝ} (s : Spectral (U^4) t) :
    (U^2 + 1).det = 0 ↔ test U t ≠ 0 := by
  constructor
  · intro h
    obtain ⟨v, hv, h₂⟩ := (Quarter.minus_iff U).mp h
    have h₄ : (U^4).mulVec v = v := by
      rw [show U^4 = U^2 * U^2 from pow_add U 2 2, ← Matrix.mulVec_mulVec,
        h₂, Matrix.mulVec_neg, h₂, neg_neg]
    have h₈ : (U^8).mulVec v = v := by
      rw [show U^8 = U^4 * U^4 from pow_add U 4 4, ← Matrix.mulVec_mulVec, h₄, h₄]
    have l : (U^8 - (t : ℂ) • (U^4) + 1).mulVec v = (2 - (t : ℂ)) • v := by
      rw [Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, h₄, h₈]
      funext i
      change v i - (t : ℂ)*v i + v i = (2 - (t : ℂ))*v i
      ring
    have val : (test U t).mulVec v = ((-2 : ℂ)*(2 - (t : ℂ))) • v := by
      rw [test, ← Matrix.mulVec_mulVec, l, Matrix.mulVec_smul,
        Matrix.sub_mulVec, Matrix.one_mulVec, h₂]
      funext i
      change (2 - (t : ℂ)) * (-v i - v i) = (-2 : ℂ)*(2 - (t : ℂ))*v i
      ring
    have nt : (t : ℂ) ≠ 2 := by
      intro ht
      apply s.nonintegral
      rw [ht]
      simpa using (isIntegral_intCast (R := ℤ) (B := ℂ) 2)
    have nz : (-2 : ℂ)*(2 - (t : ℂ)) ≠ 0 :=
      mul_ne_zero (by norm_num) (sub_ne_zero.mpr nt.symm)
    intro zero
    rw [zero, Matrix.zero_mulVec] at val
    apply hv
    funext i
    have e := congrFun val.symm i
    change (-2 : ℂ)*(2 - (t : ℂ))*v i = 0 at e
    exact (mul_eq_zero.mp e).resolve_left nz
  · intro h
    obtain ⟨i, j, live⟩ := (nonzero_iff _).mp h
    exact from_entry s i j live

theorem ordered {I : Type} [Fintype I] [DecidableEq I] [Nonempty I] {ζ : ℂ}
    (H : Matrix I I ℂ) (hz : IsPrimitiveRoot ζ 12)
    (ht : ∀ i j, H i j ^ 12 = 1) (hb : Balanced H) {t : ℝ}
    (s : Spectral (fourth H hz ht hb false) t) :
    ((letters 12 H 1)^2 + 1).det = 0 ↔ test (letters 12 H 1) t ≠ 0 := by
  rw [Fifth.ordered_fourth H hz ht hb false] at s
  exact iff_test (U := letters 12 H 1) s

/- Optional numerator-only nonvanishing check. No division at the place. -/

end BHP9.Packing.MinusGate
end
