module

public import RFT31ParityChart
public import Mathlib.Algebra.Field.ZMod

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.T39Orbit

open BoundaryFibre NinthRoster NinthRoster.CyclicFibre T39Parity

theorem primeOrbitStatement : Fact (Nat.Prime 13) := ⟨by decide⟩
attribute [local instance] primeOrbitStatement

/-- Scale the residue of a time index while preserving its parity. -/
abbrev turn (a : R) (k : Time) := slot (parity k) (a * res k)
/-- Exponent thirteen plus 66 times the residue representative. -/
abbrev power (a : R) : ℕ := 13 + 66*a.val

/-- Fourteenth power of the time root. -/
noncomputable abbrev root (ω : ℂ) := ω^14

/-- Character on the thirteen residues at the derived root. -/
noncomputable abbrev ch (ω : ℂ) (a i : R) :=
  CongruenceTorus.character (root ω) a i

/-- Masked sum after scaling the residue component of each frequency. -/
noncomputable abbrev subtotal (w : Time → ℂ) (T : Finset Time) (a : R) :=
  ∑ k ∈ T, w (turn a k)

/-- Even lift value plus the signed odd lift value. -/
noncomputable abbrev mode (P : Time → ℂ) (b : Bool) (i : R) :=
  P (base i) + sign b * P (alt i)

/-- Mask membership indicator for a specified parity and residue. -/
abbrev bit (T : Finset Time) (b : Bool) (s : R) : ℤ :=
  if slot b s ∈ T then 1 else 0

/-- Number of selected lifts of the residue. -/
abbrev mass (T : Finset Time) (s : R) := bit T false s + bit T true s
/-- Even membership indicator minus odd membership indicator. -/
abbrev diff (T : Finset Time) (s : R) := bit T false s - bit T true s

/-- Number of odd time labels in the mask. -/
abbrev oddCount (T : Finset Time) : ℤ := ∑ k ∈ T, if parity k then 1 else 0

/-- Mask size corrected by 26 times the excess of odd labels over the target. -/
abbrev residue (T : Finset Time) (n : ℕ) : ℤ :=
  (T.card : ℤ) + 26 * (oddCount T - (n : ℤ))

/-- Combined coefficient from even and odd lag values at nonzero residues. -/
noncomputable abbrev coefficient (P : Time → ℂ) (T : Finset Time) (z : R) :=
  ∑ i : R, if i = 0 then 0 else
    (mass T (z/i) : ℂ) * P (base i) + (diff T (z/i) : ℂ) * P (alt i)

/-- Ternary origin of the lag profile with Fourier values one and 27 at the anchors. -/
@[expose] def rowSource (ω : ℂ) (P w : Time → ℂ) : Prop :=
  (∃ x : Time → ℂ, (∀ i, x i ^ 3 = 1) ∧ period x = P) ∧
  read (forward ω) P = w ∧ w 0 = 1 ∧ w 13 = 27

end Legendre.Kary.Signed.Laurent.FourierNewton.T39Orbit
