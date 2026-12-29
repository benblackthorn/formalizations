module

public import RFT31SixSiteStatement
public import RFT41C14JZeroCenter
public import RFT31CyclicDual
public import RFT31TwinWhole
public import RFT31TwinBalance

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.T39Parity

open BoundaryFibre NinthRoster NinthRoster.CyclicFibre Twin

/-- Residues modulo thirteen for the parity decomposition. -/
abbrev R := @Legendre.Kary.Signed.Laurent.FourierNewton.T39Six.Site
/-- Oddness of the canonical time representative. -/
abbrev parity (j : Time) : Bool := decide (j.val % 2 = 1)
/-- Reduction of a time representative modulo thirteen. -/
abbrev res (j : Time) : R := j.val
/-- Even lift of a residue modulo thirteen. -/
abbrev base (i : R) : Time := 14 * (i.val : Time)
/-- Odd lift obtained by adding thirteen to the even lift. -/
abbrev alt (i : R) : Time := base i + 13
/-- Lift of a residue with prescribed parity. -/
abbrev slot (b : Bool) (i : R) : Time := if b then alt i else base i
/-- Time index thirteen for odd parity and zero for even parity. -/
abbrev anchor (b : Bool) : Time := if b then 13 else 0

/-- Negative sign on odd parity and positive sign on even parity. -/
noncomputable abbrev sign := @RF.T41.Fourteen.Newton.JZero.spin
/-- Translate the word by a half period. -/
noncomputable abbrev flip (x : Time → ℂ) (j : Time) := x (j+13)
/-- Sum or difference of letters half a period apart. -/
noncomputable abbrev block (x : Time → ℂ) (b : Bool) (j : Time) :=
  x j + sign b * flip x j

/-- b selects the parity at the nonzero residues; c selects the anchor. -/
abbrev cut (b c : Bool) : Finset Time :=
  Finset.univ.filter (fun k => parity k = if res k = 0 then c else b)

/-- d=false is the original A weight; d=true is B. Counts are for
the same mask, not for a fixed row's opposite profile. -/
abbrev count (d b c : Bool) : ℕ :=
  if d then
    if b then (if c then 15 else 14) else (if c then 12 else 11)
  else
    if b then (if c then 12 else 11) else (if c then 15 else 14)

/-- Half-period sign rule for the transform rows and nonvanishing of their entries. -/
@[expose] def chart (A : Time → Time → ℂ) : Prop :=
  (∀ k j, A k (j+13) = sign (parity k) * A k j) ∧ (∀ k j, A k j ≠ 0)

/-- A purely arithmetic input. It covers all proper nonempty balances,
even r=0, so the nonzero-weight claim follows rather than being assumed. -/
@[expose] def classified (d : Bool) (w : Time → ℂ) : Prop :=
  ∀ (T : Finset Time) (r : ℕ), T.Nonempty → T ≠ Finset.univ →
    (∑ k ∈ T, w k) = 26 * (r : ℂ) →
      ∃ b c : Bool, T = cut b c ∧ r = count d b c

end Legendre.Kary.Signed.Laurent.FourierNewton.T39Parity
