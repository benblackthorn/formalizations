module

public import RFT31EighteenStatement
public import RFT31PointStatement

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.Roster.Fifth.Displayed

open NinthRoster NinthRoster.CyclicFibre NinthRoster.LaurentImages
open ThreePower.Circle ThreePower.Circle.Finite29.Dephase
open Mod60 Action.Eighteen TorsionPoint

/-- The two integer coefficients of one signed sixth-root digit. -/
abbrev bin (r : ℕ) : ℤ × ℤ :=
  match r with
  | 0 => (1,0)
  | 1 => (0,1)
  | 2 => (-1,1)
  | 3 => (-1,0)
  | 4 => (0,-1)
  | _ => (1,-1)

/-- Coefficient pair for an exponent reduced modulo six. -/
abbrev code (d : ℤ) := bin (d % 6).toNat

/-- Colour exponent plus the sampled multiple of the height. -/
abbrev sampleDigit (X : Digits) (a : Fin 6) (b : Bool) (j : Time) : ℤ :=
  (X.color b j : ℤ) + (a.val : ℤ) * X.height b j

/-- Sum of encoded phase differences at the chosen lag. -/
abbrev signedLag (X : Digits) (a : Fin 6) (b : Bool) (h : Time) : ℤ × ℤ :=
  ∑ j : Time, code (sampleDigit X a b (j+h) - sampleDigit X a b j)

/-- Six samples, all 25 nonzero lags, and actual labelled words. -/
@[expose] def samples (X : Digits) : Prop :=
  ∀ (a : Fin 6) (h : Time), h ≠ 0 →
    signedLag X a false h + signedLag X a true h = (-2,0)

/-- The first check is entirely integral. No assertion about a fibre
occurs as an input. A move includes both shifts and one common time unit. -/
@[expose] def table (B : Inventory) : Prop :=
  (∀ i, Mod60.narrow (B.extra i) ∧ samples (B.extra i)) ∧
  (∀ j, Mod60.narrow (B.target j)) ∧
  ∃ e : Blocks ≃ Target, e (.inl 0) = B.opposite ∧
    ∀ k, ∃ m : Move60, accept (input B (pick k)) (B.target (e k)) m = true

/-- Allowed torsion orders with the additional divisibility requirement for reversal. -/
abbrev test (m : Fin 391) (rev : Bool) : Prop :=
  (m.val ∣ 234 ∨ m.val ∣ 312 ∨ m.val ∣ 390) ∧ ¬m.val ∣ 12 ∧
    (rev = true → 3 ∣ m.val)

/-- Selected short-window root or its inverse. -/
noncomputable abbrev parameter (m : Fin 391) (rev : Bool) :=
  if rev then (ShortWindow.point m.val)⁻¹ else ShortWindow.point m.val

/-- For each test take the lag transform of one centred physical shore. -/
noncomputable abbrev powers (ζ : ℂ) (X : Digits) (b : Bool) (m : Fin 391) (rev : Bool) :=
  CongruenceTorus.profile (ShortWindow.point 26)
    (Further.plain (raw ζ X) b (parameter m rev))

/-- The only support checks not already treated on the previous sources:
six further presentations, two shores and the bounded order-orientation list. -/
@[expose] def support (ζ : ℂ) (B : Inventory) : Prop :=
  ∀ i b m rev, test m rev → ∀ S : Finset Time, S.Nonempty → S ≠ Finset.univ →
    ∀ r : Fin 26, 0 < r.val →
      (∑ k ∈ S, powers ζ (B.extra i) b m rev k) ≠ 26 * (r.val : ℂ)

end Legendre.Kary.Signed.Laurent.FourierNewton.Roster.Fifth.Displayed
