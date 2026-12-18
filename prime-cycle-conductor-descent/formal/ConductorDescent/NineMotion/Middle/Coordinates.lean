module

public import ConductorDescent.NineMotion.Middle.Bounds
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Two tests per coordinate

The two rows of multipliers add to the constant 512. Each puts
nearly the same coefficient on the thirteen other coordinates.
The largest such coefficient gives a valid one-sided estimate.
-/

public section

namespace ConductorDescent.NineMotion.Middle

open Finset

/-- The first multiplier row at coordinate i, indexed by j. -/
@[expose] def multiplier (i j : ℕ) : ℤ :=
  let k := ((i+1)*(j+1))%29
  multiplierCoefficients.getD (min k (29-k)) 0

/-- Sum of the fourteen costs of v. -/
@[expose] def charges (v : Weights) : ℤ := ∑ j ∈ range 14, cost v j

/-- Linear combination of the costs with row i of the multiplier table. -/
@[expose] def fee (v : Weights) (i : ℕ) : ℤ := ∑ j ∈ range 14, multiplier i j * cost v j

variable {m : ℤ} {v : Weights} {i : ℕ}

private theorem rate_one (hi : i < 14) : rate (fun _ => 1) i = -1012 := by
  simp only [rate,one_mul]
  simpa only [sym, mul_comm (lag i)] using sum_sym (lag_ne hi)

theorem bill (h : Conditions m v) : charges v ≤ 96140 := by
  have he := weighted h (f := fun _ => 1) (by simp)
  have hr : (∑ i ∈ range 14, shifted v i * rate (fun _ => 1) i) =
      (∑ i ∈ range 14, shifted v i) * (-1012) := by
    rw [sum_mul]
    exact sum_congr rfl fun _ hi => congrArg (_ * ·) (rate_one (mem_range.mp hi))
  rw [hr] at he
  simp only [one_mul,sum_sub_distrib,sum_const,card_range,nsmul_eq_mul,Nat.cast_ofNat] at he
  have := (shifted_sum h).1
  unfold charges
  omega

private theorem checks : ∀ i : Fin 14,
    addUp (multiplier i) 14 = 3456 ∧
    ∀ j : Fin 14, (0 ≤ multiplier i j ∧ multiplier i j ≤ 512) ∧
      let x := addUp (fun k => multiplier i k * sym (lag k) j) 14
      if i = j then x = 3211795 else -519168 ≤ x ∧ x ≤ -513648 := by
  decide +kernel

private theorem values (hi : i < 14) :
    (∑ j ∈ range 14, multiplier i j) = 3456 ∧
    (∀ j < 14, 0 ≤ multiplier i j ∧ multiplier i j ≤ 512) ∧
    (∀ j < 14, if i = j then rate (multiplier i) j = 3211795
      else -519168 ≤ rate (multiplier i) j ∧ rate (multiplier i) j ≤ -513648) := by
  have he := checks ⟨i,hi⟩
  refine ⟨(addUp_sum _ _).symm.trans he.1,fun j hj => (he.2 ⟨j,hj⟩).1,fun j hj => ?_⟩
  have hh := (he.2 ⟨j,hj⟩).2
  simpa only [rate,addUp_sum,Fin.mk.injEq] using hh

private theorem ceiling (h : Conditions m v) (hi : i < 14)
    {f : Vector} (c r : ℤ) (hr : ∀ j < 14, rate f j ≤ c + if i = j then r else 0) :
    (∑ j ∈ range 14, shifted v j * rate f j) ≤ constant c + r * shifted v i := by
  have he := sum_le_sum (s := range 14) fun j hj =>
    mul_le_mul_of_nonneg_left (hr j (mem_range.mp hj)) (shifted_nonneg h j)
  simp only [mul_add,mul_ite,mul_zero,sum_add_distrib,sum_ite_eq,mem_range,
    ite_eq_left hi,← sum_mul] at he
  have hx : (∑ j ∈ range 14, shifted v j) * c ≤ constant c := by
    unfold constant
    split
    · exact mul_le_mul_of_nonneg_right (shifted_sum h).2 ‹_›
    exact mul_le_mul_of_nonpos_right (shifted_sum h).1 (le_of_not_ge ‹_›)
  rw [mul_comm r]
  exact he.trans (add_le_add_left hx _)

theorem intervals (h : Conditions m v) (hi : i < 14) :
    fee v i ≤ 11860560 + 3725443 * shifted v i ∧
    512 * charges v - fee v i ≤ 37626880 - 3730963 * shifted v i := by
  obtain ⟨hs,hf,hr⟩ := values hi
  constructor
  · have he := (weighted h (f := multiplier i) (fun j hj => (hf j hj).1)).trans
      (ceiling h hi (-513648) 3725443 (by
        intro j hj
        have := hr j hj
        split_ifs at * <;> omega))
    simp only [mul_sub,sum_sub_distrib,← sum_mul,hs,constant] at he
    unfold fee
    omega
  have he := (weighted h (f := fun j => 512 - multiplier i j)
    (fun j hj => sub_nonneg.mpr (hf j hj).2)).trans (ceiling h hi 1024 (-3730963) (by
      intro j hj
      have hh : rate (fun k => 512 - multiplier i k) j =
          512 * rate (fun _ => 1) j - rate (multiplier i) j := by
        simp only [rate,sub_mul,one_mul,sum_sub_distrib,← mul_sum]
      rw [hh,rate_one hj]
      have := hr j hj
      split_ifs at * <;> omega))
  simp only [mul_sub,sub_mul,sum_sub_distrib,← sum_mul,← mul_sum,hs,constant,
    sum_const,card_range,nsmul_eq_mul,Nat.cast_ofNat] at he
  unfold fee charges
  omega

end ConductorDescent.NineMotion.Middle
