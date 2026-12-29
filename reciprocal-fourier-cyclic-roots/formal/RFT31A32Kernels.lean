module

public import RFT31A32Weighted

public section

noncomputable section
namespace RFT31.OriginalSix.Pilot

/-- First linear combination of antisymmetric powers for family 32. -/
@[expose] def kM32 (t : ℂ) : ℂ :=
  -rod31 t 1 - rod31 t 3 + rod31 t 4 + rod31 t 5

/-- Second linear combination of antisymmetric powers for family 32. -/
@[expose] def kN32 (t : ℂ) : ℂ :=
  -rod31 t 1 - rod31 t 3 - rod31 t 4 - rod31 t 5

/-- On the positive node the even term is +χ, not −χ as in A31.
The odd mixed term is still subtracted. -/
theorem kernels32 {t : ℂ} (h : t^13 = 1) :
    diagonal32 t = kM32 t ∧ diagonal32 (-t) = -kM32 t ∧
    mixed32 t = chi31 t - kN32 t ∧ mixed32 (-t) = chi31 t + kN32 t := by
  obtain ⟨a,b,c⟩ := times_square31 h
  have s : star t = t^12 := by
    simpa only [pow_one] using star_pair (i:=1) (j:=12) h (by decide) rfl
  have m : diagonal32 t = kM32 t := by
    simp only [diagonal32, b, c, s, kM32, rod31]
    linear_combination -(t^3+t^9+t^11+t^2+t^8)*h
  have r : qBlock (t^2)+fBlock (t^2) - (eBlock (t^2)+dBlock (t^2)) =
      chi31 t := by
    rw [add_comm (eBlock (t^2)) (dBlock (t^2)), a, b, c, chi31]
    ring
  have ed : eBlock (t^2) - dBlock (t^2) =
      t^8+t^7+t^11 - (t^2+t^6+t^5) := by
    unfold eBlock dBlock
    linear_combination (t^7+t^11-t^5)*h
  have n : (eBlock (t^2)-dBlock (t^2))*(t+star t) = kN32 t := by
    simp only [ed, s, kN32, rod31]
    linear_combination (t^7+t^6+t^10-t-t^5-t^4)*h
  refine ⟨m,?_,?_,?_⟩
  · rw [← m]
    simp only [diagonal32, neg_sq, star_neg]
    ring
  · rw [mixed32, r, n]
  · simp only [mixed32, neg_sq, star_neg, r]
    linear_combination n

end RFT31.OriginalSix.Pilot
