module

public import Cyc22PaleyEightNoSpareOddPower
public import Mathlib.LinearAlgebra.Matrix.Adjugate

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

variable {q : C22ProjectiveRoot} {I : Type}

theorem combined_sum (S : Finset I) (f g : I → ℂ) (h : ∀ i, Coupled q (f i) (g i)) :
    Coupled q (∑ i ∈ S, f i) (∑ i ∈ S, g i) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty,Finset.sum_empty]
    exact (integral_zero q).identity
  | @insert i S hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi]
    exact (h i).sum ih

theorem combined_prod (S : Finset I) (f g : I → ℂ) (h : ∀ i, Coupled q (f i) (g i)) :
    Coupled q (∏ i ∈ S, f i) (∏ i ∈ S, g i) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty,Finset.prod_empty]
    simpa using (integral_int q 1).identity
  | @insert i S hi ih =>
    rw [Finset.prod_insert hi,Finset.prod_insert hi]
    exact (h i).product ih

variable [Fintype I] [DecidableEq I]

theorem combined_det (A B : Matrix I I ℂ) (h : ∀ i j, Coupled q (A i j) (B i j)) :
    Coupled q A.det B.det := by
  rw [Matrix.det_apply',Matrix.det_apply']
  apply combined_sum
  intro σ
  exact (integral_int q (Equiv.Perm.sign σ : ℤ)).identity.product
    (combined_prod Finset.univ _ _ fun i => h (σ i) i)

theorem from_kernel {M : Matrix I I ℂ} {v : I → ℂ} (hv : v ≠ 0)
    (h : M.mulVec v = 0) : M.det = 0 := by
  have e := congrArg (Matrix.mulVec M.adjugate) h
  rw [Matrix.mulVec_zero,Matrix.mulVec_mulVec,Matrix.adjugate_mul,
    Matrix.smul_mulVec,Matrix.one_mulVec] at e
  exact (smul_eq_zero.mp e).resolve_right hv

end NoSpare

end C22Incidence.EightField

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
