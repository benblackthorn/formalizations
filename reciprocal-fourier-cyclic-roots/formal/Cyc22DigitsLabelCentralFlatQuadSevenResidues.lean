module

public import Cyc22DigitsLabelCentralFlatQuadSevenJetInput

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.IntervalCases

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace C22Incidence.CentralFold

namespace QuadJets

open TripleJets
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

namespace Seven

namespace Exterior

open Sixth Unwind

/-- Coefficient vector of the residue of z^n modulo the centered
quartic z⁴−a z²−b z−c. Only n=0,…,9 is ever needed. -/
@[expose] def table (a b c : F) : ℕ → Row F
  | 0 => ![1,0,0,0]
  | 1 => ![0,1,0,0]
  | 2 => ![0,0,1,0]
  | 3 => ![0,0,0,1]
  | 4 => ![c,b,a,0]
  | 5 => ![0,c,b,a]
  | 6 => ![a*c,a*b,a^2+c,b]
  | 7 => ![b*c,a*c+b^2,2*a*b,a^2+c]
  | 8 => ![a^2*c+c^2,a^2*b+2*b*c,a^3+2*a*c+b^2,2*a*b]
  | 9 => ![2*a*b*c,a^2*c+c^2+2*a*b^2,3*a^2*b+2*b*c,a^3+2*a*c+b^2]
  | _ => 0

/-- Reduction table built from scaled moments and the negated product. -/
abbrev residue (A : Triple) := table (alpha A) (beta A) (-A.e)

theorem table_step (a b c : F) (n : ℕ) (hn : n ≤ 5) (j : Fin 4) :
    table a b c (n+4) j = a * table a b c (n+2) j +
      b * table a b c (n+1) j + c * table a b c n j := by
  interval_cases n <;> fin_cases j <;> simp [table] <;> ring

theorem residue_step (A : Triple) (n : ℕ) (hn : n ≤ 5) (j : Fin 4) :
    residue A (n+4) j = alpha A * residue A (n+2) j +
      beta A * residue A (n+1) j - A.e * residue A n j := by
  simpa only [residue,neg_mul,sub_eq_add_neg] using
    table_step (alpha A) (beta A) (-A.e) n hn j

theorem residue_small (A : Triple) (n : ℕ) (hn : n ≤ 3) (j : Fin 4) :
    residue A n j = if n = j.val then 1 else 0 := by
  interval_cases n <;> fin_cases j <;> simp [residue,table]

theorem read_residue {y : Quartet} (hy : Separated y) (hm : mass (slots y) = 0)
    (j : Fin 4) (m : ℕ) (h : m ≤ 9) :
    measure4 y (reader y j) m =
      (j.val.factorial : F) * residue (moments (slots y)) m j := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    by_cases h₀ : m ≤ 3
    · rw [reader_start hy j h₀,residue_small _ _ h₀ j]
      split <;> simp
    let n := m-4
    have e : m = n+4 := by omega
    rw [e,read_recur hm,residue_step _ _ (by omega : n ≤ 5),
      ih (n+2) (by omega) (by omega),ih (n+1) (by omega) (by omega),
      ih n (by omega) (by omega)]
    ring

theorem power_residue {x : Row F} (h : mass x = 0) (i : Fin 4) (m : ℕ) (hm : m ≤ 9) :
    x i ^ m = ∑ j : Fin 4, x i ^ j.val * residue (moments x) m j := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    by_cases h₀ : m ≤ 3
    · rw [Fin.sum_univ_four]
      simp only [residue_small _ m h₀]
      interval_cases m <;> simp
    let n := m-4
    have e : m = n+4 := by omega
    rw [e,slot_recur h,ih (n+2) (by omega) (by omega),
      ih (n+1) (by omega) (by omega),ih n (by omega) (by omega)]
    rw [Finset.mul_sum,Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [residue_step _ n (by omega)]
    ring

end Exterior

end Seven

end QuadJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
