module

public import Cyc22PaleySixFieldInjective
public import Cyc22PaleySixFieldPositive

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

namespace SixField

theorem decode {q : C22ProjectiveRoot} {p : Masks} (hp : p ∈ positiveSites q 6 7) :
    ∃ t : RowLabel × ColLabel, label t = p := by
  rcases p with ⟨U,V⟩
  obtain ⟨⟨k,l,hl,he,ho⟩,hc⟩ := necessary hp
  obtain ⟨i,rfl⟩ := step_onto l hl
  have hu : rowMask (k,i) = U := by
    change pack (X k (step i)) (Y k (step i)) = U
    rw [← he,← ho,pack_keys]
  rcases hc with ⟨z,j,h₁,h₂⟩|⟨z,j,h₁,h₂⟩
  · refine ⟨((k,i),(z,j,false)),Prod.ext hu ?_⟩
    change pack (longer z (fourRay j)) (shorter z (fourRay j)) = V
    rw [← h₁,← h₂,pack_keys]
  · refine ⟨((k,i),(z,j,true)),Prod.ext hu ?_⟩
    change pack (shorter z (fourRay j)) (longer z (fourRay j)) = V
    rw [← h₁,← h₂,pack_keys]

/-- Bijection from row and column labels to positive six-by-seven masks. -/
@[expose] def bijection (q : C22ProjectiveRoot) :
    (RowLabel × ColLabel) ≃ ↥(positiveSites q 6 7) where
  toFun t := ⟨label t,labelled_positive q t⟩
  invFun p := Classical.choose (decode p.property)
  left_inv t := injective (Classical.choose_spec (decode (labelled_positive q t)))
  right_inv p := Subtype.ext (Classical.choose_spec (decode p.property))

end SixField

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
