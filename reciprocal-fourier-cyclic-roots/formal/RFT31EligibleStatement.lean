module

public import RFT31NinePartitionStatements
public import RFT31NinthStatement

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.NinthRoster.NamedNine

open RigidTrace NinthFibre

/-- Actual named inputs, not an assumption that 49 labels were counted.
The exceptional entry has its own arithmetic diagnostic, outside this result. -/
@[expose] def readerFinite : Prop :=
  labelledPartition ∧
  (∀ (r : Input) (k : Index), ReaderSame (entry r) (key k) ↔ index r = k) ∧
  (∀ r : Input, ReaderSame (entry r) (key 9) ↔ r = .ternary 9) ∧
  (∀ r : Input, r ≠ .ternary 9 →
    validAtRoots (entry r) ∧ orbitScreen (entry r) ∧ fixedClass (entry r)) ∧
  (∀ k : Index, k.val ≠ 9 →
    ∃ r : Input, r ≠ .ternary 9 ∧ index r = k ∧ ReaderSame (entry r) (key k))

end Legendre.Kary.Signed.Laurent.FourierNewton.NinthRoster.NamedNine
