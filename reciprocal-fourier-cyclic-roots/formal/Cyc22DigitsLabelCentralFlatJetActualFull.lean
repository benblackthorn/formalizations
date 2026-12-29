module

public import Cyc22DigitsLabelCentralFlatJetJoint

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace C22Incidence.CentralFold

namespace TripleJets

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

variable {q : C22ProjectiveRoot} {U V : Shore}

/-- The labels give an iff with disjoint geometric branches.
Here t orders the three actual omissions only for presentation. -/
theorem actual_full :
    (U,V) ∈ sectorMasks q 2 ∧ doubles V = 0 ↔
    ∃ (b c : Bool) (h : F) (d : Bool) (y t : Labels),
      Clean y ∧ Clean t ∧ pairedRow b (Sites t) (Sites y) = U ∧
      physicalColumn (c,h,d) = V ∧
      (Coupled y (Sites t) ∨ (RowLine y (Sites t) ∧ ¬Coupled y (Sites t))) := by
  constructor
  · rintro ⟨hm,hr⟩
    obtain ⟨b,c,y,t,_,_,hy,ht,hu,h⟩ := two_refined hm
    rcases h with ⟨k,d,hv,_⟩|⟨u,v,N,m,_,hv,_⟩
    · refine ⟨b,c,k,d,y,t,hy,ht,hu,hv,?_⟩
      rw [← hu,← hv] at hm
      rw [← secant_iff]
      exact (geometric_gate q d b c k hy (three_keys ht)).mp hm
    · rw [← hv,(marked_data c m).2.2] at hr
      exact False.elim (one_ne_zero hr)
  · rintro ⟨b,c,k,d,y,t,hy,ht,rfl,rfl,h⟩
    rw [← secant_iff] at h
    exact ⟨(geometric_gate q d b c k hy (three_keys ht)).mpr h,
      (physical_data (c,k,d)).2.2⟩

end TripleJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
