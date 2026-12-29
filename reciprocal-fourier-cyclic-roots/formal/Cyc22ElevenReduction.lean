module

public import Cyc22ElevenPascal
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

public section

/- The determinant is an actual polynomial in ℤ[X]. Its vanishing
   at a complex primitive root forces integral cyclotomic divisibility. -/
noncomputable section
namespace Cyc22.Prime11
open scoped BigOperators Classical

open Polynomial
attribute [local instance] Legendre.Kary.Signed.C22PrimeNewton.primeFact

/-- Polynomial evaluation at one in the field modulo eleven. -/
abbrev residue : ℤ[X] →ₐ[ℤ] F := aeval (1 : F)
/-- Evaluation of a polynomial at the chosen complex root. -/
abbrev liftAt (ω : ℂ) : ℤ[X] →ₐ[ℤ] ℂ := aeval ω

theorem at_one {ω : ℂ} (hw : IsPrimitiveRoot ω 11) (P : ℤ[X])
    (hp : liftAt ω P = 0) : residue P = 0 := by
  have he : (cyclotomic 11 ℂ).eval ω = 0 :=
    IsPrimitiveRoot.isRoot_cyclotomic (by decide : 0 < 11) hw
  rw [cyclotomic_prime,eval_finsetSum] at he
  simp only [eval_pow,eval_X] at he
  have hω : aeval ω (cyclotomic 11 ℤ) = 0 := by
    rw [cyclotomic_prime,map_sum]
    simpa only [map_pow,aeval_X] using he
  have hi : IsIntegral ℤ ω := ⟨_,cyclotomic.monic 11 ℤ,hω⟩
  have hd : cyclotomic 11 ℤ ∣ P := by
    rw [cyclotomic_eq_minpoly hw (by decide)]
    exact minpoly.isIntegrallyClosed_dvd hi hp
  have hr : residue (cyclotomic 11 ℤ) = 0 := by
    rw [cyclotomic_prime,map_sum]
    simp only [residue,map_pow,aeval_X,one_pow,Finset.sum_const,
      Finset.card_range,nsmul_eq_mul,mul_one]
    exact (by decide : ((11 : ℕ) : F) = 0)
  obtain ⟨Q,hQ⟩ := hd
  rw [hQ,map_mul,hr,zero_mul]

theorem lift_injective {ι : Type} [Fintype ι] [DecidableEq ι]
    {ω : ℂ} (hw : IsPrimitiveRoot ω 11) (M : Matrix ι ι ℤ[X])
    (hi : Function.Injective (residue.mapMatrix M).mulVec) :
    Function.Injective ((liftAt ω).mapMatrix M).mulVec := by
  rw [Matrix.mulVec_injective_iff_isUnit,Matrix.isUnit_iff_isUnit_det,
    isUnit_iff_ne_zero,← AlgHom.map_det] at hi
  rw [Matrix.mulVec_injective_iff_isUnit,Matrix.isUnit_iff_isUnit_det,
    isUnit_iff_ne_zero,← AlgHom.map_det]
  exact fun h => hi (at_one hw M.det h)

end Cyc22.Prime11
end
