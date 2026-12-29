module

public import BHP6DitaReconstruction


public section

noncomputable section

namespace BHP6.Dita
open Complex Site
open BHMain.Exceptional
open scoped ComplexConjugate

theorem norm_unit {c : ℂ} (hc : ‖c‖ = 1) : c * conj c = 1 := by
  calc
    _ = ((‖c‖ : ℝ) : ℂ)^2 := by simpa only [ofReal_pow] using Complex.mul_conj' c
    _ = 1 := by rw [hc, ofReal_one, one_pow]

theorem extract_add (Y Z : Vel) : extract (Y+Z) = extract Y + extract Z := by
  funext j
  fin_cases j <;> simp [extract, Skew.choose, decode, oddPart] <;> ring

theorem extract_smul (t : ℝ) (Y : Vel) : extract (t • Y) = t • extract Y := by
  funext j
  fin_cases j <;> simp [extract, Skew.choose, decode, oddPart] <;> ring

end BHP6.Dita
