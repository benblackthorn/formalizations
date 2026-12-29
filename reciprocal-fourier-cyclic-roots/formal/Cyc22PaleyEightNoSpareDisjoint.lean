module

public import Cyc22PaleyEightNoSpareTop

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

theorem plus_row (w : ChannelsAt q X Y C D A B) (hxy : Disjoint X Y) :
    Within (X ∪ Y) (A+B) ∧ (∀ t ∈ X, (A+B) t = A t) ∧
      (∀ t ∈ Y, (A+B) t = B t) ∧ A+B ≠ 0 := by
  have ha : ∀ t ∈ X, (A+B) t = A t := by
    intro t ht
    have h : B t = 0 :=
      Classical.byContradiction fun e => Finset.disjoint_left.mp hxy ht (w.right t e)
    rw [Pi.add_apply,h,add_zero]
  have hb : ∀ t ∈ Y, (A+B) t = B t := by
    intro t ht
    have h : A t = 0 :=
      Classical.byContradiction fun e => Finset.disjoint_left.mp hxy (w.left t e) ht
    rw [Pi.add_apply,h,zero_add]
  refine ⟨?_,ha,hb,?_⟩
  · intro t ht
    by_cases h : A t = 0
    · rw [Pi.add_apply,h,zero_add] at ht
      exact Finset.mem_union_right _ (w.right t ht)
    exact Finset.mem_union_left _ (w.left t h)
  intro h
  apply w.nontrivial
  constructor
  · funext t
    by_contra hx
    have u := ha t (w.left t hx)
    rw [h,Pi.zero_apply] at u
    exact hx u.symm
  funext t
  by_contra hx
  have u := hb t (w.right t hx)
  rw [h,Pi.zero_apply] at u
  exact hx u.symm

theorem full_seven (w : ChannelsAt q X Y C D A B) (hxy : Disjoint X Y)
    (hr : (X ∪ Y).card = 8) (hc : C.card = 7) :
    D ⊆ C ∧ (∀ t ∈ X, A t ≠ 0) ∧ (∀ t ∈ Y, B t ≠ 0) := by
  obtain ⟨hs,ha,hb,h⟩ := plus_row w hxy
  refine ⟨?_,?_,?_⟩
  · intro t ht
    have e := w.minus t ht
    rw [ft_sub,Pi.sub_apply] at e
    apply exclude_spare hr hc hs w.plus h w.left ha
    rw [ft_add,Pi.add_apply,sub_eq_zero.mp e,two_mul]
  · intro t ht
    rw [← ha t ht]
    exact full_row hr hc hs w.plus h (Finset.mem_union_left _ ht)
  intro t ht
  rw [← hb t ht]
  exact full_row hr hc hs w.plus h (Finset.mem_union_right _ ht)

end NoSpare

end C22Incidence.EightField

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
