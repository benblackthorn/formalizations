module

public import RFT31RigidHistogram

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.NinthRoster.TripleTrace

open RigidTrace

/-- Equal counts within each nonzero residue class modulo three. -/
abbrev flatSix (v : Phase → ℤ) : Prop :=
  v 4 = v 1 ∧ v 7 = v 1 ∧ v 5 = v 2 ∧ v 8 = v 2

/-- Phase counts in the unshifted word. -/
noncomputable abbrev dcBin (w : Word) := bins w (fun _ => 1)
/-- Phase counts weighted by alternating time signs. -/
noncomputable abbrev nyBin (w : Word) := bins w parity
/-- Phase difference counts at the half-period. -/
noncomputable abbrev jumpBin (w : Word) := bins (difference w 13) (fun _ => 1)

/-- Off-axis equalities with counts two, three and three on the axis. -/
abbrev plainTest (w : Word) : Prop :=
  flatSix (dcBin w) ∧ dcBin w 0 = 2 ∧ dcBin w 3 = 3 ∧ dcBin w 6 = 3

/-- Off-axis equalities with opposite signed counts at phases three and six. -/
abbrev signedTest (w : Word) : Prop :=
  flatSix (nyBin w) ∧ nyBin w 0 = 0 ∧ nyBin w 6 = -nyBin w 3 ∧
    (nyBin w 3 = 3 ∨ nyBin w 3 = -3)

/-- Half-period counts at three and six exceed the zero count by one. -/
abbrev traceTest (w : Word) : Prop :=
  jumpBin w 3 = jumpBin w 0 + 1 ∧ jumpBin w 6 = jumpBin w 3

/-- Conjunction of the ordinary, signed and half-period tests. -/
abbrev accepted (w : Word) : Prop := plainTest w ∧ signedTest w ∧ traceTest w

end Legendre.Kary.Signed.Laurent.FourierNewton.NinthRoster.TripleTrace
