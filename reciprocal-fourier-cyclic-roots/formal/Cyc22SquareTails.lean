module

public import Cyc22SquareThreshold
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

/-- Signed binomial coefficient below the cutoff and zero above or at it. -/
@[expose] def tail (h i : ℕ) : ℤ :=
  if i < h then (-1 : ℤ)^(h-i-1) * Nat.choose (10+h) (h-i-1) else 0

theorem tail_value {S : Shore} {h : ℕ} (hs : S.card = 11+h) (i : ℕ) :
    (∑ W ∈ S.powerset, boxTerm h i W) = tail h i := by
  by_cases hi : i < h
  · have hf : ((Finset.range (S.card+1)).filter fun k => k+i+1 ≤ h) =
        Finset.range (h-i-1+1) := by
      apply Finset.ext
      intro k
      rw [Finset.mem_filter,Finset.mem_range,Finset.mem_range]
      omega
    calc
      _ = ∑ k ∈ Finset.range (S.card+1),
          S.card.choose k • (if k+i+1 ≤ h then (-1 : ℤ)^k else 0) :=
        Finset.sum_powerset_apply_card (fun k => if k+i+1 ≤ h then (-1 : ℤ)^k else 0)
      _ = ∑ k ∈ Finset.range (S.card+1), if k+i+1 ≤ h then
          (-1 : ℤ)^k * S.card.choose k else 0 := by
        refine Finset.sum_congr rfl fun k _ => ?_
        by_cases hk : k+i+1 ≤ h <;> simp only [hk,ite_true,ite_false,nsmul_eq_mul',zero_mul]
      _ = _ := by
        rw [← Finset.sum_filter,hf,tail,ite_eq_left hi,show S.card = 10+h+1 by omega]
        exact Int.alternating_sum_range_choose_eq_choose
  · rw [tail,ite_eq_right hi]
    exact Finset.sum_eq_zero fun W _ =>
      ite_eq_right (show ¬ W.card+i+1 ≤ h by omega)

/-- Index i is threshold i+1. No negative weight survives. -/
@[expose] def positiveTerm (h i : ℕ) : ℤ :=
  if i < h ∧ i < 11-h then
    (Nat.choose (10+h) (h-i-1) : ℤ) * Nat.choose (10+(11-h)) (11-h-i-1)
  else 0

private theorem three_signs {a b i : ℕ} (he : 11+a+b = 2*(10-i)) (u v : ℤ) :
    (-1 : ℤ)^11 * ((-1 : ℤ)^a * u) * ((-1 : ℤ)^b * v) = u*v := by
  calc
    _ = ((-1 : ℤ)^11 * (-1 : ℤ)^a * (-1 : ℤ)^b) * (u*v) := by ac_rfl
    _ = _ := by
      rw [← pow_add,← pow_add,he,pow_mul,show (-1 : ℤ)^2 = 1 by decide,one_pow,one_mul]

theorem tails_positive (h i : ℕ) :
    (-1 : ℤ)^11 * tail h i * tail (11-h) i = positiveTerm h i := by
  by_cases ha : i < h
  · by_cases hb : i < 11-h
    · rw [tail,ite_eq_left ha,tail,ite_eq_left hb,positiveTerm,ite_eq_left ⟨ha,hb⟩]
      exact three_signs (i := i) (by omega) _ _
    · simp only [tail,positiveTerm,hb,and_false,ite_false,mul_zero]
  · simp only [tail,positiveTerm,ha,false_and,ite_false,mul_zero,zero_mul]

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
