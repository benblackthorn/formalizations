module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.Algebra.Module.Pi
public import Mathlib.LinearAlgebra.Dual.Defs
public import Mathlib.Data.Fintype.BigOperators

public section
noncomputable section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Physical.Displayed.Endpoint.Cap
open Module
open scoped BigOperators Classical

variable (G : Type) [Fintype G] [DecidableEq G]

/-- Complex linear functionals on functions on the group. -/
abbrev Test := Dual ℂ (G → ℂ)

/-- Evaluation at one group element. -/
@[expose] def time (g : G) : Test G := LinearMap.proj g

/-- Unit coordinate vector supported at the chosen group element. -/
@[expose] def pulse (i : G) : G → ℂ := fun g => if g = i then 1 else 0

omit [DecidableEq G] in
theorem sum_action (a x : G → ℂ) :
    (∑ g : G, a g • time G g) x = ∑ g : G, a g * x g := by
  rw [← Module.Dual.eval_apply ℂ (G → ℂ) x (∑ g : G, a g • time G g), map_sum]
  refine Finset.sum_congr rfl ?_
  intro g _
  rw [map_smul, Module.Dual.eval_apply, smul_eq_mul]; rfl

theorem pulse_sum (x : G → ℂ) : (∑ g : G, x g • pulse G g) = x := by
  funext i
  change time G i (∑ g : G, x g • pulse G g) = x i
  rw [map_sum]
  change (∑ g : G, x g * (if i = g then 1 else 0)) = x i
  simp [mul_ite]

theorem reconstruction (f : Test G) : (∑ g : G, f (pulse G g) • time G g) = f := by
  apply LinearMap.ext
  intro x
  rw [sum_action]
  calc
    _ = f (∑ g : G, x g • pulse G g) := by
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro g _
      rw [map_smul,smul_eq_mul,mul_comm]
    _ = f x := by rw [pulse_sum]

/-- Identification of functionals with their values on unit vectors. -/
@[expose] def coordinates : Test G ≃ₗ[ℂ] (G → ℂ) where
  toFun f := fun g => f (pulse G g)
  invFun a := ∑ g : G, a g • time G g
  left_inv f := reconstruction G f
  right_inv a := by
    funext i
    change (∑ g : G, a g • time G g) (pulse G i) = a i
    rw [sum_action]
    simp [pulse,mul_ite]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

end Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Physical.Displayed.Endpoint.Cap
end
