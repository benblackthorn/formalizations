module

public import BHP9PrintedStatement
public import BHP3DisplayStatement

public section

open scoped Butson.DisplayNumerals

noncomputable section
namespace BHP9.Printed.ExactEdition

open Filter
open scoped Real Topology
open BHT1TensorStatement (full primed power)

/-- Proposition 9 gives defect estimates, share decay and exact levels after Fourier inflation. -/
@[expose] def claim : Prop :=
  Tendsto (fun r : ℕ => Real.sqrt (r : ℝ) * (full Complex.ofRealHom H r / (N r : ℝ)^2))
    atTop (𝓝 (Real.sqrt 3 / (4 * Real.sqrt π))) ∧
  (∃ b : ℝ, 0 < b ∧ ∀ᶠ r : ℕ in atTop,
    (r : ℝ)^7 * Real.sqrt (r : ℝ) * full (Rat.castHom ℂ) H r ≤ b * (N r : ℝ)^2) ∧
  decay H (fun _ _ => 0) ∧
  ∀ (q : ℕ) [NeZero q], 12 ∣ q →
    decay (K q) (fun _ _ => (0,0)) ∧
    ∀ r : ℕ, 0 < r → IsLeast (BHP3Printed.levels (power (K q) r)) q

end BHP9.Printed.ExactEdition
