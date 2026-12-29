module

public import Cyc22DigitsLabelCentralFlatQuadQuiet

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace C22Incidence.CentralFold

namespace QuadJets

open C22Digits.Center (sign scale gauss_eval)
open TripleJets
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

variable {q : C22ProjectiveRoot} {h r v a : F} {d : Bool} {T Y D : Keys}
  {y t : Quartet} {z : Four ℂ} {A B : Signal}

theorem rank_form (q : C22ProjectiveRoot) (b c : Bool) (h : F) (d : Bool)
    (ht : T.card = 4) (hy : Separated y) :
    (c22OrderedFourierMinor q (pairedRow b T (positions y))
      (physicalColumn (c,h,d))).rank = 10 ↔ ∃ z, Quiet4 q d y T z := by
  have h₄ := four_sites hy
  rw [channels_iff (four_data b ht h₄).1 (physical_data (c,h,d)).1
    (four_fit b (c,h,d) ht h₄) (place_sides b Tᶜ (positions y))
    (place_sides c (palette h d)ᶜ (palette h d))]
  exact ⟨fun ⟨_,_,w⟩ => ⟨_,quiet_of_word ht hy w⟩,
    fun ⟨_,p⟩ => ⟨_,_,word_of_quiet h hy p⟩⟩

theorem five_form (q : C22ProjectiveRoot) (b c : Bool) (h : F) (d : Bool)
    (ht : T.card = 4) (hy : Separated y) :
    (pairedRow b T (positions y),physicalColumn (c,h,d)) ∈ sectorMasks q 5 ↔
      ∃ z, Quiet4 q d y T z := by
  obtain ⟨hu,hb⟩ := four_data b ht (four_sites hy)
  obtain ⟨hv,he,hr⟩ := physical_data (c,h,d)
  rw [five_gate,← rank_form q b c h d ht hy]
  exact ⟨fun p => p.2.2.2.2.2,fun hk => ⟨hu,hv,hb,he,hr,hk⟩⟩

theorem five_actual {U V : Shore} :
    (U,V) ∈ sectorMasks q 5 ↔
      ∃ (b c : Bool) (h : F) (d : Bool) (y t : Quartet),
        Separated y ∧ Separated t ∧ pairedRow b (positions t) (positions y) = U ∧
        physicalColumn (c,h,d) = V ∧ ∃ z, Quiet4 q d y (positions t) z := by
  constructor
  · intro hm
    obtain ⟨y,t,b,hy,ht,hu,⟨c,h,d⟩,hv,_⟩ := five_code hm
    refine ⟨b,c,h,d,y,t,hy,ht,hu,hv,?_⟩
    rw [← hu,← hv] at hm
    exact (five_form q b c h d (four_sites ht) hy).mp hm
  rintro ⟨b,c,h,d,y,t,hy,ht,rfl,rfl,hz⟩
  exact (five_form q b c h d (four_sites ht) hy).mpr hz

theorem four_read (b c : Bool) (h : F) (ht : T.card = 4) (hy : Separated y)
    (p : Quiet4 q d y T z) :
    (c22OrderedFourierMinor q (pairedRow b T (positions y))
      (physicalColumn (c,h,d))).rank = 10 ∧
    loss q (sites (pairedRow b T (positions y),physicalColumn (c,h,d))) = 1 ∧
    lineBin q (pairedRow b T (positions y),physicalColumn (c,h,d)) =
      channelBin q (plain4A q h d y z) (plain4B q h y z) := by
  have h₄ := four_sites hy
  exact rank_bin (four_data b ht h₄).1 (physical_data (c,h,d)).1
    (four_fit b (c,h,d) ht h₄) (place_sides b Tᶜ (positions y))
    (place_sides c (palette h d)ᶜ (palette h d)) (word_of_quiet h hy p)

end QuadJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
