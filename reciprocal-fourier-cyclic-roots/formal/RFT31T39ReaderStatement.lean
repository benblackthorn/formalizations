module

public import RFT31NamedStatement

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.T39Reader

open NinthRoster NinthRoster.NinthFibre NinthRoster.CyclicFibre

open NamedNine

/-- Every common-time orbit of all three named ninth-root lists. The counts for the restricted
list are included separately. -/
@[expose] def allNamed : Prop :=
  readerFinite ∧ readerCounts ∧ namedLabels ∧
    (∀ (k : Index) (y : Pair), ReaderSame (key k) y →
      allConductors y ∧ fixedClass y) ∧
    ∀ (r : Input) (y : Pair), ReaderSame (entry r) y →
      allConductors y ∧ fixedClass y

end Legendre.Kary.Signed.Laurent.FourierNewton.T39Reader
