module

public import Cyc22PaleyBandSixUpperTieFourth
public import Cyc22PaleyBandSixUpperReturnColumns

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

namespace Upper

open IntegralJet

namespace Tied

/-- Directed normal form. Inverting the row scale is necessary to
return the ordered column triples to their original physical labels. -/
theorem opposites {q : C22ProjectiveRoot} {U V : Shore} (p : (U,V) ∈ live q)
    (hu : majority U = 5) (hv : majority V = 3) :
    V ∈ Finset.univ.image rowMask ∧
    ∃ (z l : F) (t : Bool) (M : Keys) (m b d : F),
      l ≠ 0 ∧ U = facing (arcs z l M) {z} t ∧ M.card = 5 ∧ Quintic M m 0 b (6*m*b) d := by
  obtain ⟨z,k,l,t,M,P,N,s,A,B,C,D,m,a,b,c,d,f,g,hl,hU,hV,hm,sg,x,w,h⟩ :=
    quartic_absent p hu hv
  obtain ⟨rfl,pos⟩ := balanced_signs sg w h
  have hc := calibrated_fourth pos w
  rw [hc] at x
  rw [hV]
  exact ⟨Return.long_columns k (inv_ne_zero hl) pos.opposite, z,l,t,M,m,b,d,hl,hU,hm,x⟩

end Tied

end Upper

end BandSix

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
