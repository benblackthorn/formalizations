module

public import BHPrimeFiveFact
public import BHT10OrbitUnit
public import BHT10PrimeSplit
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.RingTheory.IntegralDomain

public section

/- Cycle evaluation on the original, unanchored real tangent. -/
noncomputable section

namespace BHT10.Physical

theorem cycles_gamma (p : ℕ) [Fact p.Prime] (hp : 2 < p) :
    cycleCount (ZMod p) = (p+1)/2 + gamma (p-1) := by
  have hs := layer_sum (oddPrime hp)
  have hu := signed_sum (oddPrime hp)
  have h₁ := weight_mul (1 : (ZMod p)ˣ)
  have h₂ := weight_mul (-1 : (ZMod p)ˣ)
  rw [ZMod.card] at hs
  rw [all_weight, ZMod.card_units] at hu
  rw [orderOf_one, mul_one, ZMod.card_units] at h₁
  rw [neg_order (oddPrime hp), ZMod.card_units] at h₂
  omega

theorem gamma_four : gamma 4 = 8 := by
  unfold gamma
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_zero]
  decide

end BHT10.Physical

namespace BHT10.Fourier

open Physical

theorem real_inversion (p : ℕ) [Fact p.Prime] (hp : 2 < p) :
    Module.finrank ℝ (full p) = (9*p-3)/2 + gamma (p-1) := by
  rw [full_finrank, cycles_gamma p hp]
  omega

attribute [local instance] Butson.ShiftChart.Swap.Graph.All.fivePrime

theorem real_five : Module.finrank ℝ (full 5) = 29 := by
  rw [real_inversion 5 (by decide)]
  change 21 + gamma 4 = 29
  rw [gamma_four]

end BHT10.Fourier
