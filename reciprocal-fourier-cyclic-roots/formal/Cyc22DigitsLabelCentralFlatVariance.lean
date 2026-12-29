module

public import Cyc22DigitsLabelCentralFlatHankel
import Mathlib.Data.Finset.SDiff
import Mathlib.Data.Finset.BooleanAlgebra

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace C22Incidence.CentralFold

open C22Digits.Center (Sides cover)
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

variable {C D : Keys} {U V : Shore} {q : C22ProjectiveRoot}

/-- On a transversal all nodal weights are one. -/
theorem plain_moment (ha : Disjoint C D) (hu : C ∪ D = Finset.univ) (j : ℕ) :
    momentAt C D j = ∑ x ∈ D, x^j := by
  rw [momentAt,Finset.sdiff_eq_self_of_disjoint ha.symm]
  simp only [weightsAt,nodesAt,Finset.disjoint_iff_inter_eq_empty.mp ha,hu,
    Finset.compl_univ,Lagrange.nodal_empty,Polynomial.eval_one,one_mul]

/-- Equality of the squared sum and cardinality times the second power sum. -/
abbrev Scatter (D : Keys) : Prop :=
  (D.card : F) * (∑ x ∈ D, x^2) = (∑ x ∈ D, x)^2

theorem physical_scatter (hu : U.card = 11) (hv : V.card = 11)
    (hc : Sides V C D) (hf : Fits (U,V))
    (hr : (c22OrderedFourierMinor q U V).rank < U.card)
    (hb : bandMinority U = 2) (hv₀ : doubles V = 0) :
    Scatter D := by
  obtain ⟨hi,hs⟩ := cover hv hc
  have ha := Finset.disjoint_iff_inter_eq_empty.mpr (Finset.card_eq_zero.mp (hi.trans hv₀))
  have ht : C ∪ D = Finset.univ := by
    apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
    rw [Finset.card_univ,ZMod.card]
    omega
  have hk := central_hankel hu hv hc hf hr
  rw [hb,hv₀,Nat.sub_zero] at hk
  have hm := variance_zero hk
  simpa only [plain_moment ha ht,pow_zero,Finset.sum_const,nsmul_one,pow_one] using hm

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
