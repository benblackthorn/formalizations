module

public import RFT31NineHeightDefinitions
public import Mathlib.RingTheory.RootsOfUnity.Complex

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.NinthRoster.P17

/-- Index 16 is P17. The ternary colors have not yet been multiplied by 3. -/
abbrev color (b : Bool) (j : Time) : ℕ := (orderThree (shape 16).1 b j).val

/-- In the finite ninth-root encoding, the signed digit −1 is stored as 8.
For an arbitrary parameter the signed exponent, not its residue, must be used. -/
abbrev height (b : Bool) (j : Time) : ℤ :=
  let d := ((shape 16).2 b j).val
  if d = 8 then -1 else (d : ℤ)

/-- Family 17 letter from its colour and signed height. -/
noncomputable abbrev letter (b : Bool) (ξ t : ℂ) (j : Time) : ℂ :=
  ξ ^ color b j * t ^ height b j

/-- Forward Fourier coefficient of the chosen family 17 strand. -/
noncomputable abbrev positive (b : Bool) (ξ ω t : ℂ) (k : Time) : ℂ :=
  ∑ j : Time, letter b ξ t j * (ω ^ k.val) ^ j.val

/-- Squared modulus of the family 17 Fourier coefficient. -/
noncomputable abbrev power (b : Bool) (ξ ω t : ℂ) (k : Time) : ℂ :=
  positive b ξ ω t k * (starRingEnd ℂ) (positive b ξ ω t k)

/-- Only empty and full subsets may have a weight sum equal to an integer multiple of 26. -/
@[expose] def passes (W : Time → ℂ) : Prop :=
  ∀ (S : Finset Time) (z : ℤ), (∑ k ∈ S, W k) = 26 * (z : ℂ) →
    S = ∅ ∨ S = Finset.univ

/-- The all-torsion arithmetic screen on both signed shores of P17. -/
@[expose] def allTorsion : Prop :=
  ∀ (b : Bool) (ξ ω t : ℂ), IsPrimitiveRoot ξ 3 → IsPrimitiveRoot ω 26 →
    IsOfFinOrder t → passes (power b ξ ω t)

end Legendre.Kary.Signed.Laurent.FourierNewton.NinthRoster.P17
