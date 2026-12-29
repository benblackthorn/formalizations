module

public import RFT31WindowStatement

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.ThreePower.Circle.ShortWindow

open CongruenceTorus

/-- Orders dividing 234, 312 or 390 but not twelve. -/
@[expose] def inList (m : ℕ) : Prop :=
  (m ∣ 234 ∨ m ∣ 312 ∨ m ∣ 390) ∧ ¬m ∣ 12

/-- Complex exponential at one full turn divided by the order. -/
noncomputable abbrev point (m : ℕ) :=
  Complex.exp (2 * (Real.pi : ℂ) * Complex.I / m)

/-- The chosen root, also allowing its inverse when three divides the order. -/
@[expose] def signedChoice (m : ℕ) (z : ℂ) : Prop :=
  z = point m ∨ 3 ∣ m ∧ z = (point m)⁻¹

/-- One orientation unless 3 divides m; both if it does. -/
@[expose] def grouped (V : Chart 26) (ω : ℂ) : Prop :=
  ∀ m : ℕ, inList m → ∀ z : ℂ, signedChoice m z →
    BoundaryFibre.avoids 26 (profile ω (atPhase V z))

/-- Grouped tests and safety are equivalent for the specified narrow charts. -/
@[expose] def groupedReduction : Prop :=
  ∀ (V : Chart 26) (ω : ℂ), narrow 0 2 V → IsPrimitiveRoot ω 26 →
    (grouped V ω ↔ safe V ω)

end Legendre.Kary.Signed.Laurent.FourierNewton.ThreePower.Circle.ShortWindow
