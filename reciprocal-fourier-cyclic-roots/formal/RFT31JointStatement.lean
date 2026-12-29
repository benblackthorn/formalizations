module

public import RFT31NineReaderDefinitions
public import RFT31NinthStatement

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.NinthRoster.JointNine

open RigidTrace NinthFibre

/-- All 17 listed primitive ninth-root pairs with their original labels.
Includes the physical off-zero lag equations at every primitive root,
then the full opposite scheme and all-conductor mates on each reader image. -/
@[expose] def primitivePairs : Prop :=
  ∀ i : Index, 32 ≤ i.val → validAtRoots (key i) ∧ fixedClass (key i)

end Legendre.Kary.Signed.Laurent.FourierNewton.NinthRoster.JointNine
