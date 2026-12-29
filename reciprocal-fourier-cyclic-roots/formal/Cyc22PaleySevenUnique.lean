module

public import Cyc22PaleyColumnParent
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

namespace SevenField

private theorem overlap_limit {E : Keys} {h k : F} {b c : Bool}
    (hp : E ⊆ unshift h (colour b)) (hq : E ⊆ unshift k (colour c))
    (hn : h ≠ k ∨ b ≠ c) : E.card ≤ 3 := by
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
  have hk : k-h ≠ 0 ∨ b ≠ c :=
    hn.imp_left (fun a e => a (sub_eq_zero.mp e).symm)
  have hc := (Finset.card_le_card ht).trans (overlap_three (k-h) b c hk)
  rwa [recentre,Finset.card_image_of_injective E hi] at hc

/-- Both physical layers obey the same overlap limit: flipping both colour
bits is injective, so it cannot make distinct signed words coincide. -/
theorem signed_parent {V : Shore} {v w : ColParam} (hv : 7 ≤ V.card)
    (h : V ⊆ colCode v) (k : V ⊆ colCode w) : v = w := by
  rcases v with ⟨y,b⟩
  rcases w with ⟨z,c⟩
  by_contra hn
  have hd : y ≠ z ∨ b ≠ c := by
    by_cases e : y = z
    · exact .inr fun f => hn (Prod.ext e f)
    · exact .inl e
  have he := subkeys h 0
  have hf := subkeys k 0
  have ho := subkeys h 1
  have hp := subkeys k 1
  simp only [colCode,pack_even,pack_odd] at he hf ho hp
  have h₀ := overlap_limit he hf hd
  have h₁ := overlap_limit ho hp
    (hd.imp_right (fun d e => d (by simpa using congrArg Bool.not e)))
  have ht := key_total V
  omega

end SevenField

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
