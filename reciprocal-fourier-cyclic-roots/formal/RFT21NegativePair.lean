module

public import RFT21NegativePhase
public import Mathlib.Algebra.Group.AddChar
public import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality

public section

/- At a test vector p the quiet factor is killed by S₀(p) on
   one branch and by T₀(1/x) on the other. No division in that case. -/
noncomputable section
namespace Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Physical.Displayed.Endpoint
open BoundaryFibre
open scoped Classical

variable (G : Type) [AddCommGroup G] [Fintype G] [DecidableEq G]

theorem pair (g h : G) :
    (∑ χ : AddChar G ℂ, forward G χ g * backward G χ h) =
      if g = h then (Fintype.card G : ℂ) else 0 := by
  calc
    _ = ∑ χ : AddChar G ℂ, χ (g-h) := by
      apply Finset.sum_congr rfl
      intro χ _
      rw [sub_eq_add_neg,χ.map_add_eq_mul]
    _ = _ := by simp only [AddChar.sum_apply_eq_ite,sub_eq_zero]

theorem column (p : G → ℂ) (h : G) :
    (∑ χ : AddChar G ℂ, read (forward G) p χ * backward G χ h) =
      (Fintype.card G : ℂ) * p h := by
  simp only [BoundaryFibre.read,Finset.sum_mul]
  rw [Finset.sum_comm]
  calc
    _ = ∑ g : G, (if g=h then (Fintype.card G : ℂ) else 0) * p g := by
      apply Finset.sum_congr rfl
      intro g _
      rw [← pair G g h,Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro χ _
      rw [mul_right_comm]
    _ = _ := by simp [ite_mul]

end Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Physical.Displayed.Endpoint
