module

public import BHP12OrdinarySizes
public import BHP12ModelOptimizer

import BHP12DecoderRows

public section

/- Integer comparison for the literal physical products. The equality
   criterion quantifies over independent row and column permutations
   and arbitrary unit complex phases, not only over the test list. -/
noncomputable section

namespace Butson.DirectionLaw.Optimizer.Monomial
open Butson.ShiftChart.BaseComparison (exceptional)

theorem class_iff (π : Family 5) :
    scaled (cyclic π) (joint π) = bound (cyclic π) (joint π) ↔
      Ordinary (board exceptional) (board π) := by
  constructor
  · intro e
    exact ordinary_of_related ((Decoder.comparison π).2.2.2.mp e)
  · intro h
    obtain ⟨hc,hg⟩ := ordinary_sizes h
    rw [← hc,← hg]
    exact literal_attains

private theorem cast_scaled (c g : ℕ) (h : c ≤ g) :
    (scaled c g : ℤ) = 10*6635520*((g : ℤ)-c) := by
  unfold scaled
  rw [Int.natCast_mul,Int.natCast_mul,Int.ofNat_sub h]; rfl

private theorem cast_bound (c g : ℕ) :
    (bound c g : ℤ) = (6635520-10)*(c : ℤ)*g := by
  unfold bound
  have e : ((6635520-10 : ℕ) : ℤ) = (6635520:ℤ)-10 :=
    Int.ofNat_sub (by decide : (10:ℕ) ≤ 6635520)
  rw [Int.natCast_mul,Int.natCast_mul,e]

theorem physical_comparison (π : Family 5) :
    let c : ℤ := oneSize π
    let g : ℤ := allSize π
    0 < c ∧ c ≤ g ∧ 0 < c*g ∧ 0 < (10 : ℤ)*6635520 ∧
    10*6635520*(g-c) ≤ (6635520-10)*c*g ∧
    (10*6635520*(g-c) = (6635520-10)*c*g ↔ Ordinary (board exceptional) (board π)) := by
  dsimp only
  rw [(physical_sizes π).1,(physical_sizes π).2]
  obtain ⟨hp,hc,hb,_⟩ := Decoder.comparison π
  have hg := Nat.lt_of_lt_of_le hp hc
  have prod : (0 : ℤ) < ((cyclic π * joint π : ℕ) : ℤ) :=
    Int.ofNat_lt.mpr (Nat.mul_pos hp hg)
  rw [Int.natCast_mul] at prod
  refine ⟨Int.ofNat_lt.mpr hp,Int.ofNat_le.mpr hc,prod,by decide,?_,?_⟩
  · rw [← cast_scaled _ _ hc,← cast_bound]
    exact Int.ofNat_le.mpr hb
  · rw [← cast_scaled _ _ hc,← cast_bound,Int.ofNat_inj]
    exact class_iff π

end Butson.DirectionLaw.Optimizer.Monomial
