module

public import Cyc22DigitsLabelCentralFlatQuadSevenPairSix
import Mathlib.Algebra.BigOperators.Ring.Finset

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace C22Incidence.CentralFold

namespace QuadJets

open C22Digits.Center (Sides sides cover)
open TripleJets
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

namespace Seven

namespace Sixth

/-- Seven levels of twenty-five field coefficients. -/
abbrev Tapes := Fin 7 → Block

/-- Keep just the entries contributing to total degrees 2–6.
At phase powers 0 and 1 the constant is not needed. -/
abbrev needed (k : Fin 7) (i : Fin 25) : Prop :=
  ![1,1,0,0,0,0,0] k ≤ i.val ∧ i.val < ![25,14,10,5,3,1,1] k

/-- Selected panel coefficients stored by level and position. -/
abbrev recorded (g : Sheet) : Tapes :=
  fun k i => if needed k i then panel g k.val i else 0

theorem zero_phase (p : ℕ → F) (x : F) (n : ℕ) :
    times (phase (-0*x)) p n = phase (-x) 0 * p n := by
  rw [times,Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr (by omega : 0 < n+1))]
  · simp [phase]
  intro k _ hk
  simp only [phase,neg_zero,zero_mul,zero_pow hk,zero_div]

theorem at_zero (g : Sheet) (L M : Triple) (n : ℕ) :
    moment L M 0 g.d g.j n = installment g L M 0 n := by
  unfold moment installment
  refine Finset.sum_congr rfl fun Z _ => ?_
  rw [pairTerm,zero_phase,expense]
  exact (mul_assoc (kernel g.d g.j Z) _ _).symm

theorem at_one (g : Sheet) (L M : Triple) (n : ℕ) :
    moment L M 1 g.d g.j n =
      ∑ k ∈ Finset.range (n+1), installment g L M k (n-k) := by
  unfold moment installment
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun Z _ => ?_
  rw [pairTerm,times,Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [expense,neg_one_mul]
  exact (mul_assoc (kernel g.d g.j Z) _ _).symm

end Sixth

end Seven

end QuadJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
