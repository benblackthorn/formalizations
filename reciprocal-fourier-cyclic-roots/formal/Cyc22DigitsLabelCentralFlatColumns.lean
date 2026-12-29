module

public import Cyc22DigitsLabelCentralFlatPlace
import Mathlib.Data.Finset.BooleanAlgebra
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Prod

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace C22Incidence.CentralFold

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

/-- Orientation, translation and color choice for a physical column. -/
abbrev ColumnCode := Bool × F × Bool

/-- Column mask made from a translated palette and its complement. -/
@[expose] def physicalColumn (p : ColumnCode) : Shore :=
  place p.1 (palette p.2.1 p.2.2)ᶜ (palette p.2.1 p.2.2)

theorem palette_other (h : F) (d : Bool) : ((palette h d)ᶜ).card = 6 := by
  rw [Finset.card_compl,ZMod.card,palette_size]

theorem physical_inj : Function.Injective physicalColumn := by
  rintro ⟨s,h,d⟩ ⟨t,k,e⟩ he
  have h₀ : (palette h d).card < ((palette h d)ᶜ).card := by
    rw [palette_size,palette_other]
    decide
  have h₁ : (palette k e).card < ((palette k e)ᶜ).card := by
    rw [palette_size,palette_other]
    decide
  obtain ⟨hs,_,hd⟩ := place_unique (d := s) (e := t) h₀ h₁ he
  have heq : (h,d) = (k,e) := palette_inj hd
  exact Prod.ext hs heq

theorem physical_card : (Finset.univ.image physicalColumn).card = 44 := by
  rw [Finset.card_image_of_injective _ physical_inj,Finset.card_univ]
  unfold ColumnCode
  rw [Fintype.card_prod,Fintype.card_prod,ZMod.card]
  decide

theorem physical_flip (s : Bool) (h : F) (d : Bool) :
    (physicalColumn (s,h,d))ᶜ = physicalColumn (!s,h,d) := by
  change (place s (palette h d)ᶜ (palette h d))ᶜ = place (!s) (palette h d)ᶜ (palette h d)
  rw [place_flip,compl_compl]

theorem place_data (s : Bool) {X Y : Keys} (hs : Y.card ≤ X.card) :
    (place s X Y).card = X.card + Y.card ∧
    bandMinority (place s X Y) = Y.card ∧
    doubles (place s X Y) = (X ∩ Y).card := by
  rw [← key_total,← C22Digits.Tie.smaller,← key_inter]
  rcases place_sides s X Y with ⟨h₀,h₁⟩|⟨h₀,h₁⟩
  · rw [h₀,h₁,min_eq_right hs]
    exact ⟨rfl,rfl,rfl⟩
  · rw [h₀,h₁,min_eq_left hs,Finset.inter_comm Y X,add_comm Y.card X.card]
    exact ⟨rfl,rfl,rfl⟩

theorem physical_data (p : ColumnCode) :
    (physicalColumn p).card = 11 ∧ bandMinority (physicalColumn p) = 5 ∧
      doubles (physicalColumn p) = 0 := by
  obtain ⟨s,h,d⟩ := p
  have hk : (palette h d).card ≤ ((palette h d)ᶜ).card := by
    rw [palette_size,palette_other]
    decide
  have hm := place_data s hk
  have hd := (palette_sound h d).disjoint
  rw [Finset.disjoint_iff_inter_eq_empty.mp hd,Finset.card_empty,palette_size,palette_other] at hm
  exact hm

/-- Every sector-0 column mask occurs at exactly one code.
Nothing here says every row mask of the given sizes works. -/
theorem zero_code {U V : Shore} {q : C22ProjectiveRoot}
    (hm : (U,V) ∈ sectorMasks q 0) :
    ∃ (X Y : Keys) (s : Bool), X.card = 9 ∧ Y.card = 2 ∧ place s X Y = U ∧
      ∃! p : ColumnCode, physicalColumn p = V := by
  obtain ⟨X,Y,h,d,hxy,hx,hy,hv⟩ := zero_columns hm
  obtain ⟨s,hs⟩ := place_exact hxy
  obtain ⟨t,ht⟩ := place_exact hv
  exact ⟨X,Y,s,hx,hy,hs,(t,h,d),ht,fun _ hp => physical_inj (hp.trans ht.symm)⟩

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
