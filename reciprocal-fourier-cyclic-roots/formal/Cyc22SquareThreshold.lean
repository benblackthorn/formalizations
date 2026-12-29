module

public import Cyc22SquarePulse
public import Cyc22SquareBoxes
import Mathlib.Data.Finset.Range
import Mathlib.Data.Finset.SDiff
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

private theorem box_sizes {C : Keys} {p : Masks} (hp : p ∈ fibre C) :
    (encode C p).1.card + doubles p.2 = (keys p.1 1).card + C.card ∧
    (encode C p).2.card + (keys p.1 0).card + doubles p.2 = 11 + (keys p.2 1).card := by
  have hc := mem_fibre.mp hp
  have h₁ := Finset.card_sdiff_add_card_inter C (keys p.2 1)
  have h₂ := Finset.card_sdiff_add_card_inter (keys p.2 1) C
  rw [Finset.inter_comm] at h₂
  have hd := key_inter p.2
  rw [hc] at hd
  have hb := key_bound (keys p.1 0)
  simp only [encode,pack_size,key_compl]
  omega

private theorem shift_sign {n s t k : ℕ} (he : n+11 = s+t+2*k) :
    (-1 : ℤ)^n = (-1 : ℤ)^11 * (-1 : ℤ)^s * (-1 : ℤ)^t := by
  have h₁ : (-1 : ℤ)^11 = -1 := by decide
  have h₂ : (-1 : ℤ)^2 = 1 := by decide
  have hz : (-1 : ℤ)^(n+11) = (-1 : ℤ)^(s+t+2*k) := congrArg (fun x : ℕ => (-1 : ℤ)^x) he
  rw [pow_add,pow_add,pow_mul,h₂,one_pow,mul_one,h₁,pow_add,mul_neg_one] at hz
  rw [h₁,neg_one_mul,neg_mul,← hz,neg_neg]

theorem sign_encoding {C : Keys} {p : Masks} (hp : p ∈ fibre C) :
    signedUnit p = (-1 : ℤ)^11 * (-1 : ℤ)^((encode C p).1.card) *
      (-1 : ℤ)^((encode C p).2.card) := by
  obtain ⟨h₁,h₂⟩ := box_sizes hp
  have ha := key_total p.1
  have hb := key_total p.2
  rw [mem_fibre.mp hp] at hb
  unfold signedUnit
  exact shift_sign (k := (keys p.1 0).card + doubles p.2) (by omega)

/-- Index i denotes the positive threshold i+1. -/
theorem threshold_encoding {C : Keys} {p : Masks} (hp : p ∈ fibre C) (i : ℕ) :
    i < pulse p ↔ (encode C p).1.card+i+1 ≤ C.card ∧
      (encode C p).2.card+i+1 ≤ 11-C.card := by
  obtain ⟨h₁,h₂⟩ := box_sizes hp
  have ha := key_total p.1
  have hb := key_total p.2
  have hc := key_bound C
  rw [mem_fibre.mp hp] at hb
  unfold pulse
  omega

/-- Parity sign of the subset when its size and the index meet the cutoff. -/
@[expose] def boxTerm (h i : ℕ) (S : Shore) : ℤ :=
  if S.card+i+1 ≤ h then (-1 : ℤ)^S.card else 0

/-- Signed product sum of the two subset contributions over eleven indices. -/
@[expose] def boxScore (h : ℕ) (z : Masks) : ℤ :=
  ∑ i ∈ Finset.range 11, (-1 : ℤ)^11 * boxTerm h i z.1 * boxTerm (11-h) i z.2

theorem box_score {C : Keys} {p : Masks} (hp : p ∈ fibre C) :
    signedUnit p * (pulse p : ℤ) = boxScore C.card (encode C p) := by
  have ht := key_bound (keys p.1 0)
  have hd := majority_doubles p.2
  have hcap : pulse p ≤ 11 := by unfold pulse; omega
  have hf : ((Finset.range 11).filter fun i => i < pulse p) = Finset.range (pulse p) := by
    apply Finset.ext
    intro i
    rw [Finset.mem_filter,Finset.mem_range,Finset.mem_range]
    omega
  calc
    _ = ∑ i ∈ Finset.range 11, if i < pulse p then signedUnit p else 0 := by
      rw [← Finset.sum_filter,hf,Finset.sum_const,Finset.card_range,nsmul_eq_mul']
    _ = _ := by
      unfold boxScore
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [threshold_encoding hp,sign_encoding hp,boxTerm]
      by_cases h : (encode C p).1.card+i+1 ≤ C.card
      · simp only [h, true_and, ite_true]
        by_cases k : (encode C p).2.card+i+1 ≤ 11-C.card <;>
          simp only [k,ite_true,ite_false,mul_zero]
      · simp only [h,false_and,ite_false,mul_zero,zero_mul]

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
