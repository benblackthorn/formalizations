module

public import Cyc22DigitsLabelCentralFlatFifth
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.ZMod.Basic

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace C22Incidence.CentralFold

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

variable {S D : Keys}

theorem not_four (hc : S.card = 4) (hs : ZeroPair S) : False := by
  by_cases hz : 0 ∈ S
  · have hm : (S.erase 0).card = 3 := by rw [Finset.card_erase_of_mem hz,hc]
    apply not_three hm
    obtain ⟨h₁,h₂⟩ := hs
    rw [← Finset.add_sum_erase _ _ hz] at h₁ h₂
    exact ⟨by simpa using h₁,by simpa using h₂⟩
  have hm : (insert 0 S).card = 5 := by rw [Finset.card_insert_of_notMem hz,hc]
  have ht : ZeroPair (insert 0 S) := by
    obtain ⟨h₁,h₂⟩ := hs
    simp [ZeroPair,Finset.sum_insert hz,h₁,h₂]
  obtain ⟨r,hr⟩ := fifth_colour hm ht
  obtain ⟨z,hz'⟩ := Finset.card_pos.mp (show 0 < S.card by omega)
  have hn : z ≠ 0 := fun he => hz (he ▸ hz')
  apply pow_ne_zero 5 hn
  rw [hr z (Finset.mem_insert_of_mem hz'),← hr 0 (Finset.mem_insert_self _ _)]
  exact zero_pow (by decide)

/-- Mean of the residues in a key set. -/
@[expose] def centreKey (D : Keys) : F := (∑ x ∈ D, x) / (D.card : F)

theorem translate_scatter (h₀ : 0 < D.card) (h₁ : D.card < 11) (h : Scatter D) :
    ∃ S : Keys, S.card = D.card ∧ ZeroPair S ∧
      ∀ x ∈ D, x - centreKey D ∈ S := by
  let u := centreKey D
  let f : F → F := fun x => x-u
  have hi : Function.Injective f := fun _ _ he => sub_left_inj.mp he
  have hn : (D.card : F) ≠ 0 := by
    intro e
    have h' := ZMod.val_natCast_of_lt h₁
    rw [e,ZMod.val_zero] at h'
    exact (ne_of_gt h₀) h'.symm
  have hc : (D.card : F) * u = ∑ x ∈ D, x := by
    rw [mul_comm]
    exact div_mul_cancel₀ _ hn
  have ht : (∑ x ∈ D, x^2) = (D.card : F) * u^2 := by
    apply mul_left_cancel₀ hn
    calc
      _ = ((D.card : F)*u)^2 := h.trans (by rw [hc])
      _ = _ := by ring
  refine ⟨D.image f,Finset.card_image_of_injective D hi,⟨?_,?_⟩,
    fun _ hx => Finset.mem_image_of_mem f hx⟩
  · rw [Finset.sum_image hi.injOn]
    simp only [f,Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul,hc,sub_self]
  · rw [Finset.sum_image hi.injOn]
    have hh (x : F) : (f x)^2 = x^2 - (2*u)*x + u^2 := by unfold f; ring
    simp only [hh,Finset.sum_add_distrib,Finset.sum_sub_distrib,
      Finset.sum_const,nsmul_eq_mul]
    rw [ht,← Finset.mul_sum,← hc]
    ring

theorem scatter_colour (hl : 3 ≤ D.card) (hu : D.card ≤ 5) (h : Scatter D) :
    D.card = 5 ∧ ∃ r : F, ∀ x ∈ D, (x - centreKey D)^5 = r := by
  obtain ⟨S,hc,hs,he⟩ := translate_scatter (by omega) (by omega) h
  have h₃ : S.card ≠ 3 := fun e => not_three e hs
  have h₄ : S.card ≠ 4 := fun e => not_four e hs
  obtain ⟨r,hr⟩ := fifth_colour (by omega) hs
  exact ⟨by omega,r,fun x hx => hr _ (he x hx)⟩

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
