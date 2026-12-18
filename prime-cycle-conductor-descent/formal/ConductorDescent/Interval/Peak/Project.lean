module

public import Mathlib.Analysis.Matrix.Order
import Mathlib.Tactic.Ring

/-!
# Projecting out one eigenvector
-/

public section

namespace ConductorDescent.Interval.Peak

open Finset
open scoped Classical

universe u

namespace Full

open Matrix
open scoped Matrix ComplexOrder

variable {I : Type u} [Fintype I]

theorem norm_entry (z : ℂ) : star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [mul_comm,Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq]

private theorem minus {R : Matrix I I ℂ} (h : R.PosSemidef)
    {r : ℝ} {w : I → ℂ} (unit : ∑ i, ‖w i‖ ^ 2 = 1) (ev : R *ᵥ w = r • w) :
    (R - r • vecMulVec w (star w)).PosSemidef := by
  classical
  let P := vecMulVec w (star w)
  have self : Pᴴ = P := (posSemidef_vecMulVec_self_star w).isHermitian
  have e : star w ⬝ᵥ w = 1 := by
    simp only [dotProduct,Pi.star_apply,norm_entry,← Complex.ofReal_sum,unit,Complex.ofReal_one]
  have id : P * P = P := by
    unfold P
    rw [vecMulVec_mul_vecMulVec,e,one_smul]
  have eq : R * P = r • P := by
    unfold P
    rw [mul_vecMulVec,ev,smul_vecMulVec]
  have rev : P * R = r • P := by
    have a := congrArg Matrix.conjTranspose eq
    rwa [conjTranspose_mul,self,h.isHermitian.eq,conjTranspose_smul,star_trivial,self] at a
  have psd := h.conjTranspose_mul_mul_same (1 - P)
  rw [conjTranspose_sub,conjTranspose_one,self,sub_mul,one_mul,rev,
    mul_sub,mul_one,sub_mul,eq,Matrix.smul_mul,id,sub_self,sub_zero] at psd
  exact psd

/-- Squaring the entries, the square of a single eigenvector
still gives a lower bound in the positive semidefinite order. -/
theorem square_bound {R : Matrix I I ℂ} (h : R.PosSemidef)
    {r : ℝ} (nn : 0 ≤ r) {w : I → ℂ} (unit : ∑ i, ‖w i‖ ^ 2 = 1)
    (ev : R *ᵥ w = r • w) :
    (R ⊙ R - r^2 • vecMulVec (fun i => w i ^ 2) (star (fun i => w i ^ 2))).PosSemidef := by
  have sub := minus h unit ev
  have both := sub.hadamard (h.add ((posSemidef_vecMulVec_self_star w).smul nn))
  convert both using 1
  ext i j : 1
  simp only [hadamard_apply,Matrix.sub_apply,Matrix.add_apply,Matrix.smul_apply,Complex.real_smul,
    vecMulVec_apply,Pi.star_apply,star_pow,Complex.ofReal_pow]
  ring

theorem lower {R : Matrix I I ℂ} (h : R.PosSemidef) {r : ℝ} (nn : 0 ≤ r)
    {w : I → ℂ} (unit : ∑ i, ‖w i‖ ^ 2 = 1) (ev : R *ᵥ w = r • w)
    {z : I → ℂ} {a : ℝ} (e : star (fun i => w i ^ 2) ⬝ᵥ z = (a:ℂ)) :
    r^2*a^2 ≤ (star z ⬝ᵥ (R ⊙ R) *ᵥ z).re := by
  let f (i : I) := w i ^ 2
  have val : star z ⬝ᵥ vecMulVec f (star f) *ᵥ z = (a:ℂ)^2 := by
    have eq : star f ⬝ᵥ z = (a:ℂ) := e
    have s : vecMulVec f (star f) *ᵥ z = (a:ℂ) • f := by
      funext i
      change (fun j => f i * star f j) ⬝ᵥ z = (a:ℂ)*f i
      rw [← eq,mul_comm]
      simp only [dotProduct,mul_sum,mul_assoc]
    rw [s,dotProduct_smul,Matrix.star_dotProduct,eq,Complex.star_def,Complex.conj_ofReal,
      smul_eq_mul,sq]
  have test := (square_bound h nn unit ev).dotProduct_mulVec_nonneg z
  rw [sub_mulVec,dotProduct_sub,smul_mulVec,dotProduct_smul,val,Complex.real_smul] at test
  simpa only [← Complex.ofReal_pow,← Complex.ofReal_mul,Complex.ofReal_re] using
    (Complex.le_def.mp (sub_nonneg.mp test)).1

end Full

end ConductorDescent.Interval.Peak
