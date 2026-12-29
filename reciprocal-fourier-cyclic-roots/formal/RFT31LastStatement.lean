module

public import RFT31HalfStatement

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.ThreePower.Circle.Finite29.Carry

open AnchorSlot

/-- All order labels here share this conductor. -/
abbrev conductor : ℕ := 780

/-- One step N/p for each distinct prime divisor of 780. -/
abbrev steps : List ℕ := [390, 260, 156, 60]

/-- Successive additive differences with shifts from the given list. -/
@[expose] def diff {R : Type} [AddGroup R] (f : ℕ → R) : List ℕ → ℕ → R
  | [], n => f n
  | a :: l, n => diff f l (n+a) - diff f l n

/-- Indicator of multiples of the conductor. -/
abbrev atom (n : ℕ) : ℤ := if conductor ∣ n then 1 else 0

/-- The function is an iterated difference of a conductor-periodic function. -/
@[expose] def admissible {m : ℕ} (d : ℕ → ZMod m) : Prop :=
  ∃ e : ℕ → ZMod m, (∀ n, e (n % conductor) = e n) ∧
    ∀ n, d n = diff e steps n

/-- Exact printed outside-twelfth endpoint on the original 29 rows only. -/
@[expose] def outside29 : Prop :=
  ∀ (i : Fin 29) (b : Bool) (u ω t : ℂ) (m : ℕ), IsPrimitiveRoot u 3 →
    IsPrimitiveRoot ω 26 → 0 < m → IsPrimitiveRoot t m →
      t^12 ≠ 1 → exactFibre i b u ω t

end Legendre.Kary.Signed.Laurent.FourierNewton.ThreePower.Circle.Finite29.Carry
