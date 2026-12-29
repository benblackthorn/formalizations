module

public import Cyc22PaleyEightNoSpareContract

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

variable {q : C22ProjectiveRoot} {X Y C D : Keys} {A B : Signal} {k t z : F}

theorem minority_once (hy : Y.card = 2) (h : (X ∩ Y).card = 1) :
    ∃ k t, Y = {t,k} ∧ k ∈ X ∧ t ∉ X ∧ t ≠ k := by
  obtain ⟨u,hu⟩ := Finset.card_eq_one.mp h
  have h₀ : u ∈ X ∩ Y := by rw [hu]; exact Finset.mem_singleton_self _
  obtain ⟨hx,hu'⟩ := Finset.mem_inter.mp h₀
  have h₁ : (Y.erase u).card = 1 := by rw [Finset.card_erase_of_mem hu',hy]
  obtain ⟨v,hv⟩ := Finset.card_eq_one.mp h₁
  have h₂ : v ∈ Y.erase u := by rw [hv]; exact Finset.mem_singleton_self _
  obtain ⟨he,hw⟩ := Finset.mem_erase.mp h₂
  refine ⟨u,v,?_,hx,?_,he⟩
  · have e := Finset.insert_erase hu'
    rw [hv] at e
    exact e.symm.trans (by ext r; simp only [Finset.mem_insert,Finset.mem_singleton,or_comm])
  intro hvx
  have h₃ := Finset.mem_inter.mpr ⟨hvx,hw⟩
  rw [hu,Finset.mem_singleton] at h₃
  exact he h₃

theorem force_minority (w : ChannelsAt q X {t,k} C D A B) (he : t ≠ k)
    (n : X.card ≤ (C ∪ D).card) (hz : z ∈ C ∩ D) : B t ≠ 0 := by
  intro h
  have b : B = 0 := by
    have j := shared_ratio w.right he (shared_zero w hz)
    rw [h,zero_mul,neg_zero] at j
    funext x
    by_contra hh
    have e := w.right x hh
    simp only [Finset.mem_insert,Finset.mem_singleton] at e
    rcases e with rfl | rfl
    · exact hh h
    exact hh j
  apply w.nontrivial
  refine ⟨prime_cut (q := q) w.left ?_ n,b⟩
  intro x hx
  rcases Finset.mem_union.mp hx with hc | hd
  · simpa only [b,add_zero] using w.plus x hc
  simpa only [b,sub_zero] using w.minus x hd

end NoSpare

end C22Incidence.EightField

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
