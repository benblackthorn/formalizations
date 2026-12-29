module

import Cyc22BandEightConstantRowsShore
public import Cyc22PaleyBandEightTieCross
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

public section

open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.ConstantRows
  renaming different → apart_neg

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace BandEight

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

namespace SevenFour

open BandSeven BandSeven.Single BandSeven.Single.Factor SevenField SevenSix SevenFive

open BandSeven.Parity

/-- Four exceptional keys at multiples one, five, negative one and seven. -/
@[expose] def exceptional (s : F) : Keys := {s,5*s,-s,7*s}

variable {s t : F} {p : Panel}

theorem exceptional_mem :
    t ∈ exceptional s ↔ t = s ∨ t = 5*s ∨ t = -s ∨ t = 7*s := by
  simp only [exceptional,Finset.mem_insert,Finset.mem_singleton]

theorem exceptional_factor (t s : F) :
    t^4-s*t^3+s^2*t^2+s^3*t+ -2*s^4 =
      (t-s)*(t-5*s)*(t- -s)*(t-7*s) := by
  have char11 : (11 : F) = 0 := by decide
  linear_combination (t^2-s^2)*(s*t-3*s^2)*char11

theorem exceptional_eq (h₂ : qa p = p.total^2) (h₃ : qb p = p.total^3)
    (h₄ : qc p = -2*p.total^4) : p.points = exceptional p.total := by
  ext t
  rw [four_root,h₂,h₃,h₄,exceptional_factor,exceptional_mem]
  simp only [mul_eq_zero,sub_eq_zero,or_assoc]

theorem exceptional_live (hs : s ≠ 0) : 0 ∉ exceptional s := by
  rw [exceptional_mem]
  exact not_or.mpr ⟨hs.symm,not_or.mpr ⟨(mul_ne_zero (by decide) hs).symm,
    not_or.mpr ⟨(neg_ne_zero.mpr hs).symm,(mul_ne_zero (by decide) hs).symm⟩⟩⟩

theorem exceptional_diff (hs : s ≠ 0) :
    s ≠ 5*s ∧ s ≠ -s ∧ s ≠ 7*s ∧ 5*s ≠ -s ∧ 5*s ≠ 7*s ∧ -s ≠ 7*s := by
  have hi : Function.Injective (fun x : F => x*s) := fun _ _ => mul_right_cancel₀ hs
  exact ⟨by simpa using hi.ne (show (1:F) ≠ 5 by decide),apart_neg hs,
    by simpa using hi.ne (show (1:F) ≠ 7 by decide),
    by simpa using hi.ne (show (5:F) ≠ -1 by decide),
    hi.ne (by decide : (5:F) ≠ 7),
    by simpa using hi.ne (show (-1:F) ≠ 7 by decide)⟩

theorem exceptional_card (hs : s ≠ 0) : (exceptional s).card = 4 := by
  obtain ⟨a,b,c,d,e,f⟩ := exceptional_diff hs
  rw [exceptional,Finset.card_insert_of_notMem (by simp [a,b,c] : s ∉ ({5*s,-s,7*s} : Keys)),
    Finset.card_insert_of_notMem (by simp [d,e] : 5*s ∉ ({-s,7*s} : Keys)),
    Finset.card_insert_of_notMem (by simp [f] : -s ∉ ({7*s} : Keys)),Finset.card_singleton]

theorem exceptional_sum (hs : s ≠ 0) : (∑ x ∈ exceptional s, x) = s := by
  obtain ⟨a,b,c,d,e,f⟩ := exceptional_diff hs
  rw [exceptional,Finset.sum_insert (by simp [a,b,c] : s ∉ ({5*s,-s,7*s} : Keys)),
    Finset.sum_insert (by simp [d,e] : 5*s ∉ ({-s,7*s} : Keys)),
    Finset.sum_insert (by simp [f] : -s ∉ ({7*s} : Keys)),Finset.sum_singleton]
  have char11 : (11 : F) = 0 := by decide
  linear_combination s*char11

end SevenFour

end BandEight

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
