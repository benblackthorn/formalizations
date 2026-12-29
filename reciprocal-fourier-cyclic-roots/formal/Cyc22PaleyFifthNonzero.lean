module

public import Cyc22PaleyCentredPowers
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Erase

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact BalancedSigns spectrum two_centres)

open Legendre.Kary.Signed.C22PrimeNewton (pushed sign_fibre signed_eq pos_iff)

attribute [local instance] primeFact

/-- Sign positive on true and negative on false. -/
@[expose] def paleySignUnit (b : Bool) : F := if b then 1 else -1

private theorem fifth_is_sign : ∀ i : F, i ≠ 0 → ∃ b, i^5 = paleySignUnit b := by decide

private theorem five_signs : ∀ a b c d e : Bool,
    paleySignUnit a + (paleySignUnit b + (paleySignUnit c +
      (paleySignUnit d + paleySignUnit e))) ≠ 0 := by
  decide

/-- A sum of five fifth powers, on sites away from zero, cannot
vanish in F. No particular spectrum or ordering is assumed. -/
theorem positive_fifth {P : Keys} (hp : P.card = 5) (hn : 0 ∉ P) :
    unsignedPower P 5 ≠ 0 := by
  obtain ⟨t,ht⟩ := Finset.card_pos.mp (show 0 < P.card by omega)
  have hs : (P.erase t).card = 4 := by rw [Finset.card_erase_of_mem ht,hp]
  obtain ⟨x,y,z,w,hxy,hxz,hxw,hyz,hyw,hzw,he⟩ := Finset.card_eq_four.mp hs
  have ht' : t ≠ 0 := fun e => hn (e ▸ ht)
  have hu (i : F) (hi : i ∈ ({x,y,z,w} : Keys)) : i ≠ 0 := by
    rw [← he] at hi
    exact fun e => hn (e ▸ (Finset.mem_erase.mp hi).2)
  obtain ⟨a,ha⟩ := fifth_is_sign t ht'
  obtain ⟨b,hb⟩ := fifth_is_sign x (hu x (by simp))
  obtain ⟨c,hc⟩ := fifth_is_sign y (hu y (by simp))
  obtain ⟨d,hd⟩ := fifth_is_sign z (hu z (by simp))
  obtain ⟨e,he'⟩ := fifth_is_sign w (hu w (by simp))
  have hx : x ∉ ({y,z,w} : Keys) := by simp [hxy,hxz,hxw]
  have hy : y ∉ ({z,w} : Keys) := by simp [hyz,hyw]
  have hz : z ∉ ({w} : Keys) := by simp [hzw]
  rw [unsignedPower,← Finset.add_sum_erase _ _ ht,he,Finset.sum_insert hx,
    Finset.sum_insert hy,Finset.sum_insert hz,Finset.sum_singleton,ha,hb,hc,hd,he']
  exact five_signs _ _ _ _ _

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
