module

public import BHRamificationData
public import BHSeedJet
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Complex.RealDeriv

public section
noncomputable section

namespace BHRamification.Eighth

open BHPrintedPair.P8 (positive)
open scoped ComplexConjugate

/-- Change the fourth angle, keeping the first three fixed. -/
@[expose] def move (θ : ℝ) : Quad :=
  ![z0 0,z0 1,z0 2,-Complex.exp (Complex.I * (θ : ℂ))]

/-- Keep the transposed corner fixed for the vertical checks. -/
@[expose] def stay : Quad := tr z0

theorem move_zero : move 0 = z0 := by
  funext i
  fin_cases i <;> simp [move, z0]

theorem one : At (fun _ => 1) (1,0,0,0) 0 := At.fixed (by simp [val])

theorem two : At (fun _ => 2) (2,0,0,0) 0 := At.fixed (by norm_num [val])

theorem three : At (fun _ => 3) (3,0,0,0) 0 := At.fixed (by norm_num [val])

theorem componentNeg : Complex.I / (positive 8 ^ 3) = -(positive 8 ^ 3) := by
  have n : positive 8 ≠ 0 := Complex.exp_ne_zero _
  rw [div_eq_iff (pow_ne_zero _ n), neg_mul, ← pow_add,
    show 3 + 3 = 4 + 2 by rfl, pow_add, fourth, square]
  simp

private theorem firstTwo (a b c : ℂ) (w : ℝ → ℂ) :
    (fun θ => s ![a, b, c, w θ]) = (fun _ : ℝ => -(1 + a + b)) := rfl

theorem sH : At (fun θ => s (move θ)) (-1,0,1,-1) 0 := by
  unfold move
  rw [firstTwo (z0 0) (z0 1) (z0 2) (fun θ => -Complex.exp (Complex.I * (θ : ℂ)))]
  apply At.fixed
  simp [z0, val, square]
  ring

private theorem ep :
    HasDerivAt (fun θ : ℝ => Complex.exp (Complex.I * (θ : ℂ))) Complex.I 0 := by
  simpa using ((hasDerivAt_id' (0 : ℝ)).ofReal_comp.const_mul Complex.I).cexp

theorem tH : At (fun θ => t (move θ)) (0,0,-1,0) (0,0,1,0) := by
  constructor
  · simp [t, move, z0, val, square]
  · simpa [t, move, z0, val, square] using ep

theorem rH : At (fun θ => r (move θ)) (-1,0,1,1) (-1,0,0,0) := by
  constructor
  · simp [r, move, z0, val, square, componentNeg, Complex.inv_I]
    ring
  · simpa [r, move, z0, val, div_eq_mul_inv, Complex.inv_I] using ep.mul_const Complex.I

theorem sV : At (fun _ => s stay) (-1,0,-1,-1) 0 := by
  apply At.fixed
  simp [s, stay, tr, z0, val, square]
  ring

theorem tV : At (fun _ => t stay) (0,0,1,0) 0 := by
  apply At.fixed
  simp [t, stay, tr, z0, val, square]

theorem rV : At (fun _ => r stay) (-1,0,-1,-1) 0 := by
  apply At.fixed
  simp [r, stay, tr, z0, val, square, neg_div, componentNeg, Complex.inv_I]
  ring

end BHRamification.Eighth
end
