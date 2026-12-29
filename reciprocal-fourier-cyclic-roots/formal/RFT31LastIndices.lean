module

public import RFT31LastStatement
public import Mathlib.Data.Finset.Prod

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.ThreePower.Circle.Finite29.Carry

open HalfGuard

/-- Slot among three parameter offsets selected from five cases. -/
abbrev slot (z : Fin 5) := if z.val = 2 then 1 else if z.val = 1 ∨ z.val = 4 then 2 else 0
/-- Indicator of the last two parameter cases. -/
abbrev component (z : Fin 5) := if 3 ≤ z.val then 1 else 0
/-- Parameter exponent assembled from the index and two slot offsets. -/
abbrev parameter (j : Fin 3) (z : Fin 5) :=
  300 + 520*j.val + 585*slot z + 156*component z

/-- The same +1 shift in both factors leaves the lag ratio unchanged. -/
abbrev key (p a j : ℕ) := (520*tone p j + a*liftHeight p j) % conductor

/-- Frequency contribution plus the difference of two shifted letter codes. -/
abbrev entry (p a k h j : ℕ) :=
  690*k*h + key p a ((j+h)%26) + (conductor - key p a j)

/-- All pairs of a lag and a time label. -/
abbrev lags := (Finset.univ : Finset Label) ×ˢ (Finset.univ : Finset Label)

/-- Table index of a given frequency and lag pair. -/
abbrev entryAt (p a : ℕ) (k : Label) (z : Label × Label) :=
  entry p a k.val z.1.val z.2.val

/-- Column sum over the full square of lag and time labels. -/
abbrev col {m : ℕ} (d : ℕ → ZMod m) (p a : ℕ) (k : Label) :=
  ∑ z ∈ lags, d (entryAt p a k z)

/-- Power 520 of the common root for the colour. -/
noncomputable abbrev normU (ξ : ℂ) := ξ^520
/-- Power 690 of the common root for the Fourier transform. -/
noncomputable abbrev normW (ξ : ℂ) := ξ^690

end Legendre.Kary.Signed.Laurent.FourierNewton.ThreePower.Circle.Finite29.Carry
