module

public import Cyc22PaleyEightNoSpareRepeatLayers

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

noncomputable section

namespace C22Incidence.EightField

namespace NoSpare

open CentralFold CentralFold.TripleJets

open CentralFold.QuadJets CentralFold.QuadJets.Seven.Exterior

namespace Repeated

open FiveCut FourCut

open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.SixField
  renaming normD → wing

/-- Six major sites with a contained wing and column sets meeting only at zero. -/
structure Fixed (q : C22ProjectiveRoot) (X C D : Keys) (A B : Signal) : Prop where
  x : X.card = 6
  inside : wing ⊆ X
  c : C.card = 5
  d : D.card = 4
  together : C ∩ D = {0}
  w : ChannelsAt q X wing C D A B

variable {q : C22ProjectiveRoot} {X Y C D : Keys}

theorem Layers.normalize (f : Layers q X Y C D) :
    ∃ X C D A B, Fixed q X C D A B := by
  obtain ⟨i,j,n,e⟩ := Finset.card_eq_two.mp f.y
  obtain ⟨z,h⟩ := Finset.card_eq_one.mp f.overlap
  let s := (i-j)/2
  have t : s ≠ 0 := div_ne_zero (sub_ne_zero.mpr n) (by decide : (2:F) ≠ 0)
  let k : Chart := ⟨i-s,s,t,z⟩
  have a : k.row 1 = i := by rw [Chart.row_at]; change i-s+s*1 = i; ring
  have b : k.row (-1) = j := by
    rw [Chart.row_at]
    change i-s+s*(-1) = j
    have g : s*2 = i-j := div_mul_cancel₀ _ (by decide : (2:F) ≠ 0)
    linear_combination -g
  have d : k.col 0 = z := by rw [Chart.col_at,zero_div,add_zero]
  have p : pullKeys k.row Y = wing := by
    rw [e,pullKeys,Finset.image_insert,Finset.image_singleton,← a,← b,
      k.row.symm_apply_apply,k.row.symm_apply_apply,SixField.normD]
  have x : wing ⊆ pullKeys k.row X := by
    rw [← p]
    exact fun v g => (pull_mem _ _ v).mpr (f.small ((pull_mem _ _ v).mp g))
  have r : pullKeys k.col C ∩ pullKeys k.col D = {0} := by
    ext v
    rw [Finset.mem_inter,pull_mem,pull_mem,← Finset.mem_inter,h,
      Finset.mem_singleton,Finset.mem_singleton,← d,k.col.injective.eq_iff]
  obtain ⟨A,B,w⟩ := k.holds_iff.mpr f.live
  rw [p] at w
  exact ⟨_,_,_,A,B,(pull_card _ _).trans f.x,x,(pull_card _ _).trans f.c,
    (pull_card _ _).trans f.d,r,w⟩

end Repeated

end NoSpare

end C22Incidence.EightField

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
