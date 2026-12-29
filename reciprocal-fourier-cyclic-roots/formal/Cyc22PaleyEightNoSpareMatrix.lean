module

public import Cyc22PaleyEightNoSpareDeterminant

import Mathlib.Data.Matrix.Mul

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

noncomputable section

namespace C22Incidence.EightField

namespace NoSpare

open CentralFold CentralFold.TripleJets

open Matrix

variable {q : C22ProjectiveRoot} {I : Type} [Fintype I] [DecidableEq I]

theorem even_determinant (n : Fintype.card I = 8) {d : ℂ} (hd : IntegralAt q d 0)
    (v : I → ℂ) (hv : v ≠ 0)
    (f : I → I → ℂ) (hf : ∀ i j, IntegralAt q (f i j) 0)
    (h : ∀ i, d*v i = 2 * ∑ j, f i j * v j) :
    Coupled q (d^8) 0 := by
  let A := d • (1 : Matrix I I ℂ)
  let B : Matrix I I ℂ := Matrix.of f
  let M := A - (2 : ℂ) • B
  have zero : M.mulVec v = 0 := by
    dsimp only [M,A]
    rw [Matrix.sub_mulVec,Matrix.smul_mulVec,Matrix.smul_mulVec,Matrix.one_mulVec]
    apply sub_eq_zero.mpr
    funext i
    change d * v i = 2 * B.mulVec v i
    rw [Matrix.mulVec_apply_eq_sum]
    exact h i
  have e : Coupled q A.det M.det := by
    apply combined_det
    intro i j
    have p : IntegralAt q (A i j) 0 := by
      change IntegralAt q (d * (1 : Matrix I I ℂ) i j) 0
      rw [Matrix.one_apply]
      by_cases k : i = j
      · rw [ite_eq_left k,mul_one]
        exact hd
      rw [ite_eq_right k,mul_zero]
      exact integral_zero q
    change Coupled q (A i j) (A i j - 2 * f i j)
    exact perturb p (hf i j)
  rw [from_kernel hv zero] at e
  simpa only [A,Matrix.det_smul,Matrix.det_one,n,mul_one] using e

end NoSpare

end C22Incidence.EightField

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
