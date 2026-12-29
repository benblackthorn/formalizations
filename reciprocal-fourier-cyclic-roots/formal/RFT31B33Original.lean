module

public import RFT31B33Power

public section

noncomputable section
namespace RFT31.OriginalSix.Pilot

/-- The two odd and even choices remain independent. -/
theorem avoids_B33 : Avoids p33B := by
  intro q ω z hq hω hz S hs hl tgt hzero
  obtain ⟨_,nv,tv⟩ := torsion_phase hq hz
  have hA : (mass S tgt : ℂ) ≠ 0 := by exact_mod_cast mass_ne S tgt hs hl
  exact slope_test33 (fourier_square hω).pow_eq_one nv tv S hA
    ((residual_B33 hq hω nv S tgt).symm.trans hzero)

end RFT31.OriginalSix.Pilot
