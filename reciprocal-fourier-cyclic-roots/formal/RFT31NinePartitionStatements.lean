module

public import RFT31NineReaderDefinitions

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.NinthRoster

/-- The finite equivalence assertion, not the torsion-mate assertion. -/
@[expose] def labelledPartition : Prop :=
  (∀ i, Same (entry i) (key (index i))) ∧
  (∀ k, index (firstInput k) = k) ∧
  (∀ i j, Same (entry i) (entry j) ↔ index i = index j) ∧
  (∀ p u, 32 ≤ (circleIndex p u).val ∧ (circleIndex p u).val < 48) ∧
  (∀ a : Phase, IsUnit a ↔ ∃ u, exponent u = a) ∧
  Function.Injective exponent ∧
  (∀ x y, ReaderSame x y ↔ Same x y) ∧
  (∀ i b j, ¬ IsUnit (ternary i b j)) ∧
  (∀ p u b, Primitive (specialization p u b)) ∧
  (∀ b, Primitive (rigid b))

end Legendre.Kary.Signed.Laurent.FourierNewton.NinthRoster
