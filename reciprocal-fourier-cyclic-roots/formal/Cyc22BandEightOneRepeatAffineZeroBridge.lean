module

public import Cyc22BandEightOneRepeatIntegralBordered
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots

public section

open Legendre.Kary.Signed.C22PrimeNewton renaming F → K

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.OneRepeat

open Matrix Polynomial
attribute [local instance] Legendre.Kary.Signed.C22PrimeNewton.primeFact
open ZeroRepeat (inverseEvaluationRoot inverseEvaluationRoot_primitive)

noncomputable section

/-- Forward mounting of one normalized residue in its original parity layer. -/
@[expose] def affineKey (m a : K) (ha : a ≠ 0) : K ≃ K where
  toFun x := m+a*x
  invFun x := (x-m)/a
  left_inv x := by dsimp; field_simp [ha]; ring
  right_inv x := by dsimp; field_simp [ha]; ring

/-- The same integer polynomial has equal zero status at the two actual
primitive inverse roots. This transports zero, not an ordered mask or Fits. -/
theorem integral_zero_at_projective_inverse_iff
    (q q' : C22ProjectiveRoot) (P : ℤ[X]) :
    aeval (inverseEvaluationRoot q) P = 0 ↔
      aeval (inverseEvaluationRoot q') P = 0 := by
  have forward (u v : C22ProjectiveRoot)
      (hz : aeval (inverseEvaluationRoot u) P = 0) :
      aeval (inverseEvaluationRoot v) P = 0 := by
    have hu := inverseEvaluationRoot_primitive u
    have hv := inverseEvaluationRoot_primitive v
    have hpos : 0 < (11 : ℕ) := by decide
    have dv := minpoly.isIntegrallyClosed_dvd (hu.isIntegral hpos) hz
    rw [← cyclotomic_eq_minpoly hu hpos, cyclotomic_eq_minpoly hv hpos] at dv
    obtain ⟨D,hD⟩ := dv
    rw [hD,map_mul,minpoly.aeval,zero_mul]
  exact ⟨forward q q', forward q' q⟩

/-- Apply the existing physical-to-integral readback to both matrices.
The entrywise premise is the affine diagonal identity for the native
bordered matrices. This bridge assumes no rank or Fits statement. -/
theorem integralBordered_zero_transport_of_diagonal
    {Z H Z' H' : Finset K} (q q' : C22ProjectiveRoot)
    (N N' : Finset K) (h l r h' l' r' : K) (lr : l ≠ r) (lr' : l' ≠ r')
    (z : Fin 5 ≃ ↥Z) (a : Fin 4 ≃ ↥H)
    (z' : Fin 5 ≃ ↥Z') (a' : Fin 4 ≃ ↥H')
    (R S : Fin 5 → ℂ) (hR : ∀ i, R i ≠ 0) (hS : ∀ j, S j ≠ 0)
    (entrywise :
      (fun i j => borderedEntry q Z H N h l r (z i) (originalBorderOrder a j) :
          Matrix (Fin 5) (Fin 5) ℂ) =
        Matrix.diagonal R *
          (Matrix.of fun i j : Fin 5 => borderedEntry q' Z' H' N' h' l' r' (z' i)
            (originalBorderOrder a' j)) *
          Matrix.diagonal S) :
    aeval (inverseEvaluationRoot q) (integralBordered N h l r z a).det = 0 ↔
      aeval (inverseEvaluationRoot q) (integralBordered N' h' l' r' z' a').det = 0 := by
  rw [integral_zero_at_projective_inverse_iff q q'
    (integralBordered N' h' l' r' z' a').det]
  rw [integralBordered_eval_det q N h l r lr z a,
    integralBordered_eval_det q' N' h' l' r' lr' z' a', entrywise]
  have nr : (Matrix.diagonal R).det ≠ 0 := by
    rw [Matrix.det_diagonal]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => hR i
  have ns : (Matrix.diagonal S).det ≠ 0 := by
    rw [Matrix.det_diagonal]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => hS i
  simp only [Matrix.det_mul, mul_eq_zero, nr, ns, border_shift_nonzero, false_or, or_false]
  rfl

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.OneRepeat
