module

public import BHT10PrimeRim
public import Mathlib.LinearAlgebra.Prod

public section

/- Full real tangent on the original bit-key matrix. No orbit enumeration
   is required to state this identity. -/
noncomputable section

namespace BHT10.Fourier

/-- Real tangent coordinates consisting of two margins and one scalar per reflection cycle. -/
def coordinates (p : ℕ) [Fact p.Prime] :
    full p ≃ₗ[ℝ] ((Rim p × Rim p) × (Physical.Cycles (ZMod p) → ℝ)) :=
  (combine p).symm.trans
    ((plusChart p).prodCongr ((actualMixed p).trans (Physical.chart (ZMod p)).symm))

theorem full_finrank (p : ℕ) [Fact p.Prime] :
    Module.finrank ℝ (full p) = (4*p-2) + Physical.cycleCount (ZMod p) := by
  let := Physical.cycleType (ZMod p)
  rw [(coordinates p).finrank_eq, Module.finrank_prod, rims_finrank,
    Module.finrank_fintype_fun_eq_card]; rfl

end BHT10.Fourier
