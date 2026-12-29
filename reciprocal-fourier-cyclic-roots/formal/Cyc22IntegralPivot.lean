module

public import Cyc22IntegralSpecialize
public import Mathlib.LinearAlgebra.Matrix.Adjugate

/-! Finite square pivots: injectivity is used only over the prime field. -/

public section

open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
namespace IntegralJet

open Polynomial

variable {I : Type} [Fintype I] [DecidableEq I]

/-- Triviality of the kernel of a matrix over the residue field. -/
@[expose] def kernelFree (M : Matrix I I F) : Prop :=
  ∀ x : I → F, (∀ i, (∑ j, M i j * x j) = 0) → ∀ j, x j = 0

theorem det_live {M : Matrix I I F} (h : kernelFree M) : M.det ≠ 0 := by
  let f : (I → F) → I → F := fun x i => ∑ j, M i j * x j
  have hi : Function.Injective f := by
    intro x y he
    funext j
    apply sub_eq_zero.mp
    refine h (fun i => x i - y i) ?_ j
    intro i
    simp only [mul_sub, Finset.sum_sub_distrib]
    exact sub_eq_zero.mpr (congrFun he i)
  have hs := Finite.surjective_of_injective hi
  let w (j : I) := Classical.choose (hs (fun i => if i = j then 1 else 0))
  have hw (j : I) : f (w j) = fun i => if i = j then 1 else 0 :=
    Classical.choose_spec (hs (fun i => if i = j then 1 else 0))
  let N : Matrix I I F := Matrix.of fun i j => w j i
  have e : M * N = 1 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    exact congrFun (hw j) i
  have d := congrArg Matrix.det e
  rw [Matrix.det_mul, Matrix.det_one] at d
  intro hz
  rw [hz, zero_mul] at d
  exact zero_ne_one d

theorem live_lift (q : C22ProjectiveRoot) (B : Matrix I I ℤ[X])
    (h : kernelFree ((atInt (0 : F)).mapMatrix B)) :
    atInt (capWave q 1 - 1) B.det ≠ 0 := by
  apply nonzero_of_residue q
  rw [RingHom.map_det]
  exact det_live h

theorem adj_apply (B : Matrix I I ℤ[X]) {R : Type} [CommRing R]
    (f : ℤ[X] →+* R) (x : I → R) (i : I) :
    (∑ j, f (B.adjugate i j) * ∑ k, f (B j k) * x k) = f B.det * x i := by
  simp only [Finset.mul_sum, ← mul_assoc]
  rw [Finset.sum_comm, Finset.sum_eq_single i]
  · rw [← Finset.sum_mul]
    simp_rw [← map_mul]
    rw [← map_sum, ← Matrix.mul_apply, Matrix.adjugate_mul,
      Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, ite_eq_left rfl, mul_one]
  · intro k _ hk
    rw [← Finset.sum_mul]
    simp_rw [← map_mul]
    rw [← map_sum, ← Matrix.mul_apply, Matrix.adjugate_mul,
      Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, ite_eq_right (Ne.symm hk),
      mul_zero, map_zero, zero_mul]
  · simp

end IntegralJet
end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
