module

public import BHP12FamilyRates
public import BHT11BaseAdapter

import BHP12OrdinaryOptimum
import Mathlib.Data.Int.Cast.Basic
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Algebra.Order.Ring.Cast
import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.Order.GroupWithZero.Basic
import BHP12ModelOptimizer

public section

/- The comparison is exact in the ordered field. The only variable
   denominators here are cardinalities of nonempty physical images. -/
noncomputable section

namespace Butson.DirectionLaw.Optimizer.Monomial.FamilyRates
open Butson.ShiftChart.BaseComparison (exceptional)

private theorem cast_eq_iff (m n : ℤ) : (m : ℝ) = n ↔ m = n := by
  constructor
  · intro h
    exact le_antisymm (Int.cast_le.mp h.le) (Int.cast_le.mp h.ge)
  · exact fun e => congrArg (fun t : ℤ => (t : ℝ)) e

private theorem quot_eq {a b c d : ℝ} (hb : 0 < b) (hd : 0 < d) :
    a / b = c / d ↔ a*d = c*b := by
  constructor
  · intro h
    exact le_antisymm ((div_le_div_iff₀ hb hd).mp h.le) ((div_le_div_iff₀ hd hb).mp h.ge)
  · intro h
    exact le_antisymm ((div_le_div_iff₀ hb hd).mpr h.le) ((div_le_div_iff₀ hd hb).mpr h.ge)

theorem attained_rate : rate exceptional = 1 / (10:ℝ) - 1 / 6635520 := by
  rw [rate,(physical_sizes exceptional).1,(physical_sizes exceptional).2,
    exceptional_orders.1,exceptional_orders.2]; norm_num

theorem compare_rate (π : Family 5) :
    0 ≤ rate π ∧ rate π ≤ rate exceptional ∧
    (rate π = rate exceptional ↔ Ordinary (board exceptional) (board π)) := by
  let c : ℝ := oneSize π
  let g : ℝ := allSize π
  have h := physical_comparison π
  dsimp only at h
  obtain ⟨cp,cg,_,_,b,e⟩ := h
  have pc : 0 < c := by
    have v : ((0:ℤ) : ℝ) < ((oneSize π : ℤ) : ℝ) := Int.cast_lt.mpr cp
    simpa only [c,Int.cast_zero,Int.cast_natCast] using v
  have le : c ≤ g := by
    have v : ((oneSize π : ℤ) : ℝ) ≤ ((allSize π : ℤ) : ℝ) := Int.cast_le.mpr cg
    simpa only [c,g,Int.cast_natCast] using v
  have pg : 0 < g := lt_of_lt_of_le pc le
  have pos : 0 < c*g := mul_pos pc pg
  have ten : 0 < (10:ℝ)*6635520 := by norm_num
  have less : 10*6635520*(g-c) ≤ (6635520-10)*c*g := by
    have v : ((10*6635520*((allSize π : ℤ)-oneSize π) : ℤ) : ℝ) ≤
        (((6635520-10)*(oneSize π : ℤ)*allSize π : ℤ) : ℝ) := Int.cast_le.mpr b
    simpa only [c,g,Int.cast_mul,Int.cast_sub,Int.cast_ofNat,Int.cast_natCast] using v
  have same : 10*6635520*(g-c) = (6635520-10)*c*g ↔
      Ordinary (board exceptional) (board π) := by
    have v := (cast_eq_iff _ _).trans e
    simpa only [c,g,Int.cast_mul,Int.cast_sub,Int.cast_ofNat,Int.cast_natCast] using v
  have lhs : rate π = (g-c)/(c*g) := by
    change 1/c-1/g = _
    rw [div_sub_div 1 1 pc.ne' pg.ne',one_mul,mul_one]
  have rhs : rate exceptional = ((6635520:ℝ)-10)/(10*6635520) := by
    rw [attained_rate,div_sub_div 1 1 (by norm_num : (10:ℝ) ≠ 0)
      (by norm_num : (6635520:ℝ) ≠ 0),one_mul,mul_one]
  rw [lhs,rhs,div_le_div_iff₀ pos ten,quot_eq pos ten,
    mul_comm (g-c) (10*6635520),← mul_assoc ((6635520:ℝ)-10) c g]
  exact ⟨div_nonneg (sub_nonneg.mpr le) pos.le,less,same⟩

end Butson.DirectionLaw.Optimizer.Monomial.FamilyRates
