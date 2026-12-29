module

import Cyc22IntegralDual
public import Cyc22PaleyBandEightHighTriple

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace BandEight

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

namespace SevenSix

open BandSeven BandSeven.Single BandSeven.Single.Factor SevenField

open BandSeven.Parity

/-- On the SAME three holes and the opposite pair, no aggregate count
or rank assumption enters the relative degree-three test. -/
theorem necessary {i : Index} {H : Keys} {d : F} {q : C22ProjectiveRoot}
    (ha : Admitted (code i) H (dyad d)) (hd : d ≠ 0)
    (v : Circuit q (code i) H (dyad d)) :
    i.1 = 0 ∧ ∃ h : F, h ≠ 0 ∧ H = triple h ∧
      (Mirror (frameType i) ∨ dyad d = dyad (2*h)) := by
  rw [← basis_points] at v
  obtain ⟨u⟩ := integral_dual (basis i).points
  obtain ⟨b,w,P⟩ := recover_inlet (basis i).card ha.three v u
  obtain ⟨A,B,C,hc⟩ := cubic_exists ha.three
  have hs := P.center hc hd ha.apart
  obtain ⟨hQ,hB⟩ := basis_grade hs
  obtain ⟨hA,hC⟩ := P.holes_center hc hd ha.apart hQ
  subst A
  subst C
  obtain ⟨h,hh,hb,ht⟩ := triple_roots hc ha.three
  refine ⟨(basis_origin i).mp hs,h,hh,ht,?_⟩
  rcases P.last hc hd ha.apart with h₁|h₂
  · exact Or.inl (hB.mp h₁)
  · right
    apply dyad_square
    rw [hb] at h₂
    linear_combination h₂

end SevenSix

end BandEight

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
