module

public import RFT31TriCounts
public import RFT31JointEncoder

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.NinthRoster.Ternary26

open TripleTrace

/-- Uniform off-axis triples and the prescribed excess at three and six. -/
abbrev centered (v : Phase → ℤ) : Prop :=
  flatSix v ∧ v 3 = v 0 + 1 ∧ v 6 = v 3

/-- Centered letter and half-period counts together with the signed test. -/
abbrev checkedWord (w : Word) : Prop :=
  centered (dcBin w) ∧ signedTest w ∧ centered (jumpBin w)

/-- Word tests on both ternary strands and the thirteen pooled residue tests. -/
abbrev checkedKey (i : Fin 32) : Prop :=
  (∀ b, checkedWord (ternary i b)) ∧ JointNine.halfBank (ternary i)

end Legendre.Kary.Signed.Laurent.FourierNewton.NinthRoster.Ternary26
