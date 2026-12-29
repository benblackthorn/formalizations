module

public import Cyc22DigitsLabelCentralFlatJetColumns
import Mathlib.Algebra.BigOperators.Ring.Finset

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace C22Incidence.CentralFold

namespace TripleJets

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

/-- Quadratic contribution formed from two power-sum minors. -/
abbrev sqMin (N : Keys) := 2*(minorAt N 0 1 4 - 2*minorAt N 0 2 3)
/-- Cubic contribution formed from the prescribed power-sum minors. -/
abbrev cuMin (N : Keys) := 2*minorAt N 0 1 5 - 5*minorAt N 0 2 4 + 20*minorAt N 1 2 3
/-- Stopping condition on the leading minors and their moment corrections. -/
abbrev Cut (N : Keys) :=
  Stops (minorAt N 0 1 2) (minorAt N 0 1 3) (sqMin N) (cuMin N)

variable (N : Keys)

theorem leading_read : Whole N flatWeight = fullScale * minorAt N 0 1 2 := by
  rw [← ordered_read N (i := 0) (j := 1) (k := 2)
        (by decide) (by decide) (by decide)]
  simp only [Whole,wholeRate,flatWeight,Function.const_apply,orderedAt,mul_one,zero_alt]

theorem linear_read : Whole N total = fullScale * minorAt N 0 1 3 := by
  rw [← ordered_read N (i := 0) (j := 1) (k := 3)
        (by decide) (by decide) (by decide)]
  simp only [Whole,wholeRate,orderedAt,← first_alt,mul_assoc]

theorem quadratic_read : 3 * Whole N sqr = fullScale * sqMin N := by
  calc
    _ = 2 * (orderedAt N 0 1 4 - 2 * orderedAt N 0 2 3) := by
      simp only [Whole,wholeRate,orderedAt,Finset.mul_sum,← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun a _ => ?_)
      refine Finset.sum_congr rfl (fun b _ => ?_)
      refine Finset.sum_congr rfl (fun c _ => ?_)
      generalize fieldInk N a * fieldInk N b * fieldInk N c = w
      generalize (![a,b,c] : Labels) = x
      calc
        _ = w * (vdm x * (vdm x * (3*sqr x))) := by ring
        _ = _ := by rw [square_alt]; ring
    _ = _ := by
      rw [ordered_read N (i := 0) (j := 1) (k := 4)
        (by decide) (by decide) (by decide),
        ordered_read N (i := 0) (j := 2) (k := 3)
        (by decide) (by decide) (by decide),sqMin]
      ring

theorem cubic_read : 9 * Whole N cub = fullScale * cuMin N := by
  calc
    _ = 2 * orderedAt N 0 1 5 - 5 * orderedAt N 0 2 4 + 20 * orderedAt N 1 2 3 := by
      simp only [Whole,wholeRate,orderedAt,Finset.mul_sum,← Finset.sum_sub_distrib,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun a _ => ?_)
      refine Finset.sum_congr rfl (fun b _ => ?_)
      refine Finset.sum_congr rfl (fun c _ => ?_)
      generalize fieldInk N a * fieldInk N b * fieldInk N c = w
      generalize (![a,b,c] : Labels) = x
      calc
        _ = w * (vdm x * (vdm x * (9*cub x))) := by ring
        _ = _ := by rw [cube_alt]; ring
    _ = _ := by
      rw [ordered_read N (i := 0) (j := 1) (k := 5)
        (by decide) (by decide) (by decide),
        ordered_read N (i := 0) (j := 2) (k := 4)
        (by decide) (by decide) (by decide),
        ordered_read N (i := 1) (j := 2) (k := 3)
        (by decide) (by decide) (by decide),cuMin]
      ring

theorem cut_blocks (h : Cut N) : Blocked N := by
  have hk : fullScale ≠ 0 := by decide
  rcases h with h₀|⟨h₁,h₂,h₃⟩
  · exact .inl (by rw [leading_read]; exact mul_ne_zero hk h₀)
  refine .inr ⟨by rw [linear_read]; exact mul_ne_zero hk h₁,?_,?_⟩
  · intro e
    exact mul_ne_zero hk h₂ ((quadratic_read N).symm.trans (by rw [e,mul_zero]))
  · intro e
    exact mul_ne_zero hk h₃ ((cubic_read N).symm.trans (by rw [e,mul_zero]))

end TripleJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
