module

public import Cyc22PaleyEightNoSpareSplitRow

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

variable {q : C22ProjectiveRoot} {X Y C D : Keys} {A B : Signal}

theorem row_union (w : ChannelsAt q X Y C D A B) : Within (X ∪ Y) (A+B) := by
  intro x hx
  by_cases h : A x = 0
  · rw [Pi.add_apply,h,zero_add] at hx
    exact Finset.mem_union_right _ (w.right x hx)
  exact Finset.mem_union_left _ (w.left x h)

/-- A doubled column zero makes the two minority coefficients
proportional. A singleton time sample of that same channel rules
out eight distinct signed column keys. -/
theorem overlap_cost (w : ChannelsAt q X Y C D A B)
    (hy : Y.card = 2) (h : (X ∩ Y).card = 1) (hr : (X ∪ Y).card ≤ 8)
    (ht : 8 ≤ (C ∪ D).card) : Disjoint C D := by
  obtain ⟨k,t,rfl,_,hu,he⟩ := minority_once hy h
  refine Finset.disjoint_left.mpr ?_
  intro z hz₀ hz₁
  have hz := Finset.mem_inter.mpr ⟨hz₀,hz₁⟩
  have sub : X ⊆ X ∪ ({t,k} : Keys) := Finset.subset_union_left
  have nx := (Finset.card_le_card sub).trans (hr.trans ht)
  have hb := force_minority w he nx hz
  have ha : A t = 0 := Classical.byContradiction fun e => hu (w.left t e)
  have ee : (A+B) t = B t := by rw [Pi.add_apply,ha,zero_add]
  obtain ⟨T,ht₀,ht₁⟩ := Finset.exists_subset_card_eq ht
  apply even_eight_values (q := q) hr ht₁ (row_union w) (t := t) (by rw [ee]; exact hb)
  intro x hx
  rw [ee]
  rcases Finset.mem_union.mp (ht₀ hx) with hc | hd
  · rw [w.plus x hc]
    exact ⟨0,map_zero _,by rw [map_zero,mul_zero]⟩
  have j := w.minus x hd
  rw [ft_sub,Pi.sub_apply] at j
  rw [ft_add,Pi.add_apply,sub_eq_zero.mp j,← two_mul]
  exact shared_price w.right he (shared_zero w hz) x

end NoSpare

end C22Incidence.EightField

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
