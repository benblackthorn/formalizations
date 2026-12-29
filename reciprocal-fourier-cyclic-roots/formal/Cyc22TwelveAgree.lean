module

public import Cyc22TwelveCharacter
public import Cyc22TwelveGapPower
import Mathlib.Data.Finset.Card

public section

open Legendre.Kary.Signed.C22PrimeNewton renaming F → K

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Twelve
noncomputable section
open scoped BigOperators

/-- Residues with equal fifth powers at consecutive arguments. -/
@[expose] def agree : Finset K := Finset.univ.filter fun x => x^5 = (x-1)^5

theorem agree_mem {x : K} : x ∈ agree ↔ x^5 = (x-1)^5 := by simp [agree]

theorem agree_no_zero : 0 ∉ agree := by
  let : Fact (Nat.Prime 11) := ⟨by decide⟩
  rw [agree_mem,zero_pow (by decide : 5 ≠ 0),zero_sub]
  exact Ne.symm (pow_ne_zero 5 (neg_ne_zero.mpr one_ne_zero))

theorem agree_no_one : 1 ∉ agree := by
  rw [agree_mem,one_pow,sub_self,zero_pow (by decide : 5 ≠ 0)]
  exact one_ne_zero

theorem agree_flip (x : K) : 1-x ∈ agree ↔ x ∈ agree := by
  rw [agree_mem,agree_mem,show (1-x)^5 = -(x-1)^5 by ring,
    show (1-x-1)^5 = -x^5 by ring,neg_inj,eq_comm]

theorem fifth_product (x : K) :
    x^5 * (x-1)^5 =
      (if x ∈ agree then (2:K) else 0) - 1 +
      (if x = 0 then 1 else 0) + (if x = 1 then 1 else 0) := by
  by_cases h0 : x = 0
  · subst x; simp [agree_no_zero]
  by_cases h1 : x = 1
  · subst x; simp [agree_no_one]
  rw [ite_eq_right h0,ite_eq_right h1,add_zero,add_zero]
  have hx := fifth h0
  have hy := fifth (sub_ne_zero.mpr h1)
  by_cases he : x ∈ agree
  · rw [ite_eq_left he,(Gap.agree hx hy).mpr (agree_mem.mp he)]
    ring
  · rw [ite_eq_right he]
    have hd : x^5 ≠ (x-1)^5 := mt agree_mem.mpr he
    rcases Gap.pm_product hx hy with hp | hp
    · exact (hd ((Gap.agree hx hy).mp hp)).elim
    · rw [hp,zero_sub]

theorem agree_size : agree.card = 4 := by
  let : Fact (Nat.Prime 11) := ⟨by decide⟩
  have hsum : (∑ x : K, x^5 * (x-1)^5) = -1 := by
    simpa only [Gap.eta_at,sub_zero,Gap.eta_top,one_mul] using
      Gap.sum55 (Gap.eta_degree 0).le (Gap.eta_degree 1).le
  have h : (agree.card : K) * 2 - 11 + 1 + 1 = -1 := by
    rw [← hsum]
    simp_rw [fifth_product]
    have hf : (Finset.univ.filter fun x => x ∈ agree) = agree := by ext x; simp
    rw [Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_sub_distrib,
      ← Finset.sum_filter,hf]
    simp [K,ZMod.card,nsmul_eq_mul]
  have hc : (agree.card : K) = 4 := by
    apply mul_right_cancel₀ (by decide : (2 : K) ≠ 0)
    have hh : (agree.card : K)*2 = -1-1-1+11 := by rw [← h]; ring
    exact hh.trans (by decide)
  have hv := congrArg ZMod.val hc
  rw [ZMod.val_natCast,show (4:K).val = 4 by decide] at hv
  have hb := Finset.card_le_univ agree
  rw [show Fintype.card K = 11 by simp [K,ZMod.card]] at hb
  omega

end
end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Twelve
