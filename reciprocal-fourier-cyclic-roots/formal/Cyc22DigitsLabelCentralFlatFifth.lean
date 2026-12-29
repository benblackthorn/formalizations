module

public import Cyc22DigitsLabelCentralFlatQuartic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.FieldTheory.Finite.Basic

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace C22Incidence.CentralFold

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

/-- Simultaneous vanishing of the first two power sums. -/
abbrev ZeroPair (S : Keys) : Prop :=
  (∑ x ∈ S, x) = 0 ∧ (∑ x ∈ S, x^2) = 0

theorem undo_cube (x : F) : (x^3)^7 = x := by
  calc
    _ = x^11 * x^10 := by ring
    _ = x * x^10 := by rw [ZMod.pow_card]
    _ = x^11 := by ring
    _ = x := ZMod.pow_card _

theorem not_three {S : Keys} (hc : S.card = 3) (hs : ZeroPair S) : False := by
  obtain ⟨a,b,c,hab,hac,hbc,rfl⟩ := Finset.card_eq_three.mp hc
  obtain ⟨h₁,h₂⟩ := hs
  simp [hab,hac,hbc] at h₁ h₂
  apply hab
  rw [← undo_cube a,← undo_cube b]
  refine congrArg (fun u : F => u^7) ?_
  apply sub_eq_zero.mp
  apply mul_left_cancel₀ (by decide : (2 : F) ≠ 0)
  calc
    _ = (a-b)*((a^2+(b^2+c^2)) + (a+(b+c))*(a+b-c)) := by ring
    _ = 2 * 0 := by rw [h₁,h₂]; ring

/-- Keep the first and second sums before using any higher
moment. No assumption on a cubic or quartic sum enters here. -/
theorem fifth_colour {S : Keys} (hc : S.card = 5) (hs : ZeroPair S) :
    ∃ r : F, ∀ x ∈ S, x^5 = r := by
  obtain ⟨a,ha,b,hb,hab⟩ := Finset.one_lt_card.mp (show 1 < S.card by omega)
  have hb' : b ∈ S.erase a := Finset.mem_erase.mpr ⟨Ne.symm hab,hb⟩
  have ht : ((S.erase a).erase b).card = 3 := by
    rw [Finset.card_erase_of_mem hb',Finset.card_erase_of_mem ha,hc]
  obtain ⟨c,d,e,hcd,hce,hde,ht⟩ := Finset.card_eq_three.mp ht
  let p := a*b*(c+d+e) + (a+b)*(c*d+c*e+d*e) + c*d*e
  let q := -(a*b*(c*d+c*e+d*e) + (a+b)*c*d*e)
  let r := a*b*c*d*e
  obtain ⟨h₁,h₂⟩ := hs
  rw [← Finset.add_sum_erase _ _ ha,← Finset.add_sum_erase _ _ hb',ht] at h₁ h₂
  simp [hcd,hce,hde] at h₁ h₂
  have he (x : F) (hx : x ∈ S) : x^5 = p*x^2 + q*x + r := by
    have hz : (x-a)*(x-b)*(x-c)*(x-d)*(x-e) = 0 := by
      by_cases hax : x = a
      · rw [hax,sub_self,zero_mul,zero_mul,zero_mul,zero_mul]
      by_cases hbx : x = b
      · rw [hbx,sub_self,mul_zero,zero_mul,zero_mul,zero_mul]
      have h : x ∈ (S.erase a).erase b :=
        Finset.mem_erase.mpr ⟨hbx,Finset.mem_erase.mpr ⟨hax,hx⟩⟩
      rw [ht] at h
      simp only [Finset.mem_insert,Finset.mem_singleton] at h
      rcases h with rfl|rfl|rfl <;> simp
    apply sub_eq_zero.mp
    apply mul_left_cancel₀ (by decide : (2 : F) ≠ 0)
    calc
      _ = 2*((x-a)*(x-b)*(x-c)*(x-d)*(x-e)) +
          2*(a+(b+(c+(d+e))))*x^4 +
          ((a^2+(b^2+(c^2+(d^2+e^2))))-(a+(b+(c+(d+e))))^2)*x^3 := by
            unfold p q r
            ring
      _ = 2 * 0 := by rw [hz,h₁,h₂]; ring
  obtain ⟨hp,hq⟩ := fifth_rigid hc he
  exact ⟨r,fun x hx => by simpa only [hp,hq,zero_mul,zero_add] using he x hx⟩

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
