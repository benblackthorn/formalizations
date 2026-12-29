module

import Cyc22RestNonsquare
public import Cyc22PaleyBandSevenSingleQuotient
public import Cyc22PaleySixFieldVieta
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card

public section

open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.TwoDouble
  renaming tenth_power → tenth

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace BandSeven

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

namespace Single

open SevenField

namespace Factor

open SixField

theorem opposite_factor (x : F) :
    opposite 0 2 6 x = (x-1)*(x-3)*(x-4)*(x-6)*(x-7) := by
  have h₁ : (x-3)*(x-4) = x^2+4*x+1 := by
    have char11 : (11 : F) = 0 := by decide
    linear_combination (1-x)*char11
  have h₂ : (x-6)*(x-7) = x^2-2*x+9 := by
    have char11 : (11 : F) = 0 := by decide
    linear_combination (3-x)*char11
  calc
    _ = (x-1)*(x^2+4*x+1)*(x^2-2*x+9) := by
      unfold opposite
      have char11 : (11 : F) = 0 := by decide
      linear_combination (1+2*x-3*x^2)*char11
    _ = _ := by rw [← h₁,← h₂]; ring

/-- The normalized complement, including the excluded zero. -/
@[expose] def fan : Keys := {0,1,3,4,6,7}

theorem fan_bound : fan.card ≤ 6 := by
  have h₁ := Finset.card_insert_le (0:F) ({1,3,4,6,7}:Keys)
  have h₂ := Finset.card_insert_le (1:F) ({3,4,6,7}:Keys)
  have h₃ := Finset.card_insert_le (3:F) ({4,6,7}:Keys)
  have h₄ := Finset.card_insert_le (4:F) ({6,7}:Keys)
  have h₅ := Finset.card_insert_le (6:F) ({7}:Keys)
  rw [Finset.card_singleton] at h₅
  unfold fan
  omega

theorem off_axis (r : Five) (hs : r.keys.card = 5) (hz : 0 ∉ r.keys)
    (h₁ : r.sym1 id = 1) (h₂ : r.sym2 id = 1) : r.keysᶜ = fan := by
  have h (x : F) : r.via id x = primary (r.sym3 id) (r.sym4 id) (r.sym5 id) x := by
    rw [Five.via,h₁,h₂,primary,one_mul,one_mul]
  have he := edges hs hz (a := r.sym3 id) (b := r.sym4 id) (c := r.sym5 id)
    (fun x hx => (h x).symm.trans ((r.field_zero x).mpr hx))
  obtain ⟨ha,hb,hc⟩ := he.value
  apply Finset.eq_of_subset_of_card_le
  · intro x hx
    have hx' := Finset.mem_compl.mp hx
    by_cases hn : x = 0
    · exact Finset.mem_insert.mpr (.inl hn)
    have hp := product _ _ _ x he
    rw [tenth hn,sub_self,← h] at hp
    have hq := (mul_eq_zero.mp hp).resolve_left (mt (r.field_zero x).mp hx')
    rw [ha,hb,hc,opposite_factor] at hq
    simp only [mul_eq_zero,sub_eq_zero,or_assoc] at hq
    simp only [fan,Finset.mem_insert,Finset.mem_singleton]
    exact .inr hq
  · rw [Finset.card_compl,ZMod.card,hs]
    exact fan_bound

end Factor

end Single

end BandSeven

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
