module

public import Cyc22PaleyBandSixGateSum
public import Cyc22PaleyBandSixCubicColumns

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

namespace BandSix

open SixField

namespace Gate

/-- All ordered 4+2 vs 3+3 visits have the same column restriction.
The implication is necessary, not sufficient for an arbitrary row mask. -/
theorem physical_column {q : C22ProjectiveRoot} {U V : Shore}
    (h : (U,V) ∈ live q) (hu : majority U = 4) : V ∈ Cubic.columns := by
  obtain ⟨ha,hb,hv,hr⟩ := live_iff.mp h
  obtain ⟨hm,hd⟩ : majority V = 3 ∧ doubles V ≤ 1 := by
    rcases (visit_shape ha hb hv).2 with ⟨e,_,_⟩|⟨e,_,_⟩|⟨_,e,f⟩
    · omega
    · omega
    exact ⟨e,f⟩
  have hk := key_sizes V
  have hh := key_total V
  have hj := key_majority V
  have hp : (keys V 0).card = 3 := by omega
  have hn : (keys V 1).card = 3 := by omega
  have hs := same_sum hp hn (actual_fault (q := q) (U := U)
    (by omega) hu.symm (by decide) (by omega) (by omega))
  refine Cubic.column_mem.mpr ⟨4*(∑ x ∈ keys V 0, x),⟨hp,?_⟩,⟨hn,?_⟩,?_⟩
  · rw [← mul_assoc,show (3:F)*4 = 1 by decide,one_mul]
  · rw [← mul_assoc,show (3:F)*4 = 1 by decide,one_mul,hs]
  · intro h'
    rw [h',Finset.union_self] at hk
    omega

end Gate

end BandSix

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
