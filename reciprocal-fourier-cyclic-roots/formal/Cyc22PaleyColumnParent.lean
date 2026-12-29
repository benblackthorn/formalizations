module

public import Cyc22PaleySubmasks
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact BalancedSigns spectrum two_centres)

open Legendre.Kary.Signed.C22PrimeNewton (pushed sign_fibre signed_eq pos_iff)

attribute [local instance] primeFact

/-- Four pairs of colours at eleven relative shifts, including zero.
The identical shift and colour are the sole exception. -/
theorem overlap_three : ∀ t : F, ∀ b c : Bool, t ≠ 0 ∨ b ≠ c →
    (colour b ∩ unshift t (colour c)).card ≤ 3 := by decide

private theorem key_match {E : Keys} {h k : F} {b c : Bool}
    (he : 4 ≤ E.card) (hp : E ⊆ unshift h (colour b)) (hq : E ⊆ unshift k (colour c)) :
    h = k ∧ b = c := by
  have ht : recentre h E ⊆ colour b ∩ unshift (k-h) (colour c) := by
    intro i hi
    obtain ⟨r,hr,rfl⟩ := Finset.mem_image.mp hi
    obtain ⟨u,hu,hu'⟩ := Finset.mem_image.mp (hp hr)
    obtain ⟨v,hv,hv'⟩ := Finset.mem_image.mp (hq hr)
    refine Finset.mem_inter.mpr ⟨?_,Finset.mem_image.mpr ⟨v,hv,?_⟩⟩
    · rw [← hu',add_sub_cancel_right]
      exact hu
    · rw [← hv']
      ring
  have hi : Function.Injective (fun x : F => x-h) := by
    intro x y e
    simpa only [sub_add_cancel] using congrArg (fun v => v+h) e
  have hn : ¬ (k-h ≠ 0 ∨ b ≠ c) := by
    intro hne
    have hc := (Finset.card_le_card ht).trans (overlap_three (k-h) b c hne)
    rw [recentre,Finset.card_image_of_injective E hi] at hc
    omega
  have hz : k-h = 0 := by by_contra e; exact hn (.inl e)
  exact ⟨(sub_eq_zero.mp hz).symm,by by_contra e; exact hn (.inr e)⟩

theorem column_parent_unique {V : Shore} (hv : V.card = 9) {v w : ColParam}
    (h : V ⊆ colCode v) (k : V ⊆ colCode w) : v = w := by
  rcases v with ⟨y,b⟩
  rcases w with ⟨z,c⟩
  have he := subkeys h 0
  have hf := subkeys k 0
  have ho := subkeys h 1
  simp only [colCode,pack_even,pack_odd] at he hf ho
  have ht := key_total V
  have hm := Finset.card_le_card ho
  rw [unshift_card,colour_card] at hm
  obtain ⟨rfl,rfl⟩ := key_match (E := keys V 0) (by omega) he hf
  rfl

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
