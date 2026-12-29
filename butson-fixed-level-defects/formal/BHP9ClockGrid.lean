module

public import BHC5ClockPower

public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.Fintype.Prod

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Matrix.Diagonal

public section

/- Two copies of the one-coordinate transform, on the ordered clock site
   (row, column), with positive synthesis and negative analysis. -/
noncomputable section
namespace BHP9.Clock.Grid
open Butson.FourierLetter (tone)
open Butson.SheetMeasure.Partial

open Butson.SheetMeasure.Partial renaming Sites → Site

variable {q : ℕ} [NeZero q] {η : ℂ}

/-- Positive-frequency Fourier matrix on the clock residues. -/
@[expose] def forward (q : ℕ) (η : ℂ) : Matrix (ZMod q) (ZMod q) ℂ :=
  Matrix.of fun a m => tone η (1 * a * m)

/-- Inverse Fourier matrix with the negative frequency convention and factor `1/q`. -/
def backward (q : ℕ) (η : ℂ) : Matrix (ZMod q) (ZMod q) ℂ :=
  Matrix.of fun m a => (q : ℂ)⁻¹ * tone η (-1 * m * a)

private theorem decode (η : ℂ) (v : ZMod q → ℂ) :
    (backward q η).mulVec v = analyze η (fun _ => v) 0 := by
  funext i
  change (∑ j, ((q : ℂ)⁻¹ * tone η (-1 * i * j)) * v j) =
    (q : ℂ)⁻¹ * ∑ j, tone η (-1 * i * j) * v j
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_assoc _ _ _

private theorem inverse (hz : IsPrimitiveRoot η q) (hq : (q : ℂ) ≠ 0) :
    backward q η * forward q η = 1 ∧ forward q η * backward q η = 1 := by
  constructor
  · apply Matrix.mulVec_injective
    funext v
    rw [← Matrix.mulVec_mulVec, Matrix.one_mulVec, decode]
    exact congrFun (analyze_synth hz hq (fun _ => v)) 0
  · apply Matrix.mulVec_injective
    funext v
    rw [← Matrix.mulVec_mulVec, Matrix.one_mulVec, decode]
    exact congrFun (synth_analyze hz hq (fun _ => v)) 0

/-- Tensor two copies of the same change of basis on row and column frequencies. -/
@[expose] def square (M : Matrix (ZMod q) (ZMod q) ℂ) : Matrix (Site q) (Site q) ℂ :=
  Matrix.of fun x z => M x.1 z.1 * M x.2 z.2

private theorem doubled {M N : Matrix (ZMod q) (ZMod q) ℂ} (h : M * N = 1) :
    square M * square N = 1 := by
  apply Matrix.ext
  intro x z
  calc
    _ = (M * N) x.1 z.1 * (M * N) x.2 z.2 := by
      rw [Matrix.mul_apply, Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_prod_type,
        Finset.sum_mul]
      refine Finset.sum_congr rfl ?_
      intro i _
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro j _
      exact mul_mul_mul_comm (M x.1 i) (M x.2 j) (N i z.1) (N j z.2)
    _ = _ := by
      rw [h, Matrix.one_apply, Matrix.one_apply, Matrix.one_apply]
      rcases x with ⟨x,y⟩
      rcases z with ⟨a,b⟩
      by_cases e : x = a <;> by_cases f : y = b <;> simp [e,f]

theorem basis (hz : IsPrimitiveRoot η q) (hq : (q : ℂ) ≠ 0) :
    square (backward q η) * square (forward q η) = 1 ∧
    square (forward q η) * square (backward q η) = 1 :=
  ⟨doubled (inverse hz hq).1, doubled (inverse hz hq).2⟩

end BHP9.Clock.Grid
end
