module

public import RFT31NineTernaryDefinitions
public import Mathlib.RingTheory.RootsOfUnity.Complex

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.NinthRoster.RigidTrace

/-- Fourier coefficient of the word read at a ninth root. -/
noncomputable abbrev amplitude (w : Word) (ξ ω : ℂ) (k : Time) : ℂ :=
  ∑ j : Time, ξ ^ (w j).val * (ω ^ k.val) ^ j.val

/-- Positive-frequency actual power. -/
noncomputable abbrev energy (w : Word) (ξ ω : ℂ) (k : Time) : ℂ :=
  amplitude w ξ ω k * (starRingEnd ℂ) (amplitude w ξ ω k)

/-- Sum of the root raised to each cyclic phase difference. -/
noncomputable abbrev autocorrelation (w : Word) (ξ : ℂ) (h : Time) : ℂ :=
  ∑ j : Time, ξ ^ (w (j + h) - w j).val

/-- The two conclusions are not interchangeable. -/
@[expose] def twoTests (W : Time → ℂ) : Prop :=
  (∀ (S : Finset Time) (q : ℚ), ∑ k ∈ S, W k = (q : ℂ) →
    (q : ℂ) = 27 * (S.card : ℂ) - (if (0 : Time) ∈ S then 26 else 0)) ∧
  (∀ (S : Finset Time) (z : ℤ), ∑ k ∈ S, W k = 26 * (z : ℂ) →
    S = ∅ ∨ S = Finset.univ)

end Legendre.Kary.Signed.Laurent.FourierNewton.NinthRoster.RigidTrace
