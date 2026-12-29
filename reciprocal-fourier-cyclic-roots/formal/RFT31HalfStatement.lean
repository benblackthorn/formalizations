module

public import RFT31SlotStatement

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.ThreePower.Circle.Finite29.HalfGuard

open AnchorSlot

/-- Time and frequency labels modulo 26. -/
abbrev Label := @Legendre.Kary.Signed.Laurent.FourierNewton.NinthRoster.Time

/-- Proper interior mask equality, with all original frequency labels. -/
@[expose] def obstruction (w : Label → ℂ) (S : Finset Label) (r : ℕ) : Prop :=
  S.Nonempty ∧ S ≠ Finset.univ ∧ 0 < r ∧ r < 26 ∧ (∑ k ∈ S, w k) = 26 * (r : ℂ)

/-- The second disjunct is a set of possible orders, not a claim of collisions. -/
@[expose] def remains (m : ℕ) : Prop :=
  m ∣ 12 ∨ (13 ∣ m ∧ (m ∣ 156 ∨ m ∣ 390))

/-- An obstruction for one of the 29 starts forces a remaining parameter order. -/
@[expose] def residual29 : Prop :=
  ∀ (i : Fin 29) (b : Bool) (u ω t : ℂ) (m : ℕ), IsPrimitiveRoot u 3 →
    IsPrimitiveRoot ω 26 → 0 < m → IsPrimitiveRoot t m →
    ∀ S r, obstruction (individual i b u ω t) S r → remains m

end Legendre.Kary.Signed.Laurent.FourierNewton.ThreePower.Circle.Finite29.HalfGuard
