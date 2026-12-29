module

public import Cyc22DigitsLabelCentralFlatJetPaletteOnly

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

/-- Preserve the same two physical parity placements, the actual
row triples and the complex channel witness. -/
theorem two_refined (hm : (U,V) ∈ sectorMasks q 2) :
    ∃ (b c : Bool) (y t : Labels) (A B : Signal),
      Clean y ∧ Clean t ∧ pairedRow b (Sites t) (Sites y) = U ∧
      ((∃ h d, physicalColumn (c,h,d) = V ∧
         ChannelsAt q (Sites t)ᶜ (Sites y) (palette h d)ᶜ (palette h d) A B) ∨
       (∃ u v N, InBand u v N ∧ 3 ≤ N.card ∧ markedColumn c u v N = V ∧
         ChannelsAt q (Sites t)ᶜ (Sites y) (bright v N) (dark u N) A B ∧
         signedBorder N y t u v = 0 ∧ Tests y t (borderRate N u v))) := by
  obtain ⟨b,c,y,t,hy,ht,hu,h⟩ := sector_two_data hm
  rcases h with ⟨N,A,B,hl,hk,hv,w⟩|⟨u,v,N,A,B,m,hn,hv,w⟩
  · have he := whole_tests hy ht (integral_whole ht hy w)
    obtain ⟨r,d,rfl⟩ := necessary_colour hy ht hl hk he
    exact ⟨b,c,y,t,A,B,hy,ht,hu,.inl ⟨r,d,hv,w⟩⟩
  · have he := integral_border ht hy m.toMarks w
    exact ⟨b,c,y,t,A,B,hy,ht,hu,.inr ⟨u,v,N,m,hn,hv,w,he,border_tests hy ht he⟩⟩

end TripleJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
