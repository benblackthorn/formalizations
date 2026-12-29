module

public import Cyc22PaleyBandEightTieAxisTags
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Image
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sets

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace BandEight

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

namespace SevenFour

open BandSeven BandSeven.Single BandSeven.Single.Factor SevenField SevenSix SevenFive

theorem axis_inj (q : C22ProjectiveRoot) : Function.Injective axisMask := by
  rintro ⟨⟨y,z⟩,b,I,i,J⟩ ⟨⟨x,w⟩,c,R,j,S⟩ he
  have hu := (axial_supply q z (row_size I) (free_size J).1 (free_size J).2).1
  have hv := (axial_supply q w (row_size R) (free_size S).1 (free_size S).2).1
  change labels y b false (spread I.val) (move z (axial i)) (move z (spread J.val)) =
    labels x c false (spread R.val) (move w (axial j)) (move w (spread S.val)) at he
  obtain ⟨hy,hb,hk,hh,hn⟩ := tie_inj hu hv he
  obtain ⟨hz,hi⟩ := axial_read hh
  subst j
  subst w
  have hI : I = R := Subtype.ext (spread_inj hk)
  have hJ : J = S := Subtype.ext (spread_inj (move_inj hn))
  rw [hy,hb,hI,hJ]

attribute [local irreducible] centerPart

theorem axis_image (q : C22ProjectiveRoot) :
    centerPart q = Finset.univ.image axisMask := by
  ext T
  rw [center_on_masks,mem_image_univ_iff_mem_range,Set.mem_range]
  constructor
  · rintro ⟨y,z,b,I,i,J,hI,hJ,hi,rfl⟩
    let a : RowChoice := ⟨I,Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,hI⟩⟩
    obtain ⟨t,rfl⟩ := make_free hJ hi
    exact ⟨((y,z),b,a,⟨i,t⟩),rfl⟩
  · intro ht
    obtain ⟨⟨⟨y,z⟩,b,I,i,J⟩,rfl⟩ := ht
    exact ⟨y,z,b,I.val,i,J.val,row_size I,(free_size J).1,(free_size J).2,rfl⟩

theorem axis_population (q : C22ProjectiveRoot) : (centerPart q).card = 72600 := by
  rw [axis_image q,Finset.card_image_of_injective _ (axis_inj q),
    Finset.card_univ,axis_tag_card]

/-- Original ordered positives: signed tie with priority parity zero.
Neither contact orientation nor a historical comparison enters. -/
theorem seven_four (q : C22ProjectiveRoot) :
    ((positiveSites q 8 8).filter fun T =>
      majority T.1 = 7 ∧ majority T.2 = 4).card = 217800 := by
  change (tied q).card = _
  rw [tie_split q,axis_population q]

end SevenFour

end BandEight

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
