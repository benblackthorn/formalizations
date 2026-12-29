module

public import RFT31CircleStatement
public import RFT31EdgeStatement

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.ThreePower.Circle.ShortWindow

open CongruenceTorus

/-- Exactly three finite groups of test points. -/
@[expose] def window (z : ℂ) : Prop := z ^ 234 = 1 ∨ z ^ 312 = 1 ∨ z ^ 390 = 1

/-- The function avoids the target in the test window outside the twelfth roots. -/
@[expose] def checkedLevel (f : ℂ → ℂ) (c : ℂ) : Prop :=
  ∀ z : ℂ, window z → z ^ 12 ≠ 1 → f z ≠ c

/-- Sum of the chart profile over the chosen frequency mask. -/
noncomputable abbrev amount (V : Chart 26) (ω : ℂ) (S : Finset (ZMod 26)) (t : ℂ) :=
  ∑ k ∈ S, profile ω (atPhase V t) k

/-- Finite input: one actual Fourier labelling, the points in the
window outside the twelfth roots, and proper interior subset levels. -/
@[expose] def checked (V : Chart 26) (ω : ℂ) : Prop :=
  ∀ z : ℂ, window z → z ^ 12 ≠ 1 → BoundaryFibre.avoids 26 (profile ω (atPhase V z))

/-- Avoidance at torsion outside twelfth roots and away from finitely many nonzero parameters. -/
@[expose] def safe (V : Chart 26) (ω : ℂ) : Prop :=
  (∀ z : ℂ, IsOfFinOrder z → z ^ 12 ≠ 1 →
    BoundaryFibre.avoids 26 (profile ω (atPhase V z))) ∧
  (∃ E : Set ℂ, E.Finite ∧ ∀ z : ℂ, z ≠ 0 → z ∉ E →
    BoundaryFibre.avoids 26 (profile ω (atPhase V z)))

/-- Finite checks suffice for safety of the specified narrow charts. -/
@[expose] def finiteReduction : Prop :=
  ∀ (V : Chart 26) (ω : ℂ), narrow 0 2 V → IsPrimitiveRoot ω 26 →
    checked V ω → safe V ω

end Legendre.Kary.Signed.Laurent.FourierNewton.ThreePower.Circle.ShortWindow
