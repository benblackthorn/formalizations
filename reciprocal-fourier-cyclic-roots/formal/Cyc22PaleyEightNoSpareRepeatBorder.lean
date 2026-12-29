module

public import Cyc22PaleyEightNoSpareRepeatBlade

import Mathlib.Algebra.BigOperators.Ring.Finset

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

noncomputable section

namespace C22Incidence.EightField

namespace NoSpare

open CentralFold CentralFold.TripleJets

open CentralFold.QuadJets CentralFold.QuadJets.Seven.Exterior

namespace Repeated

open FiveCut FourCut

variable {q : C22ProjectiveRoot} {X C D : Keys} {A B : Signal}
  {t : Quartet} {m : CentralFold.TripleJets.Labels}

theorem Fixed.outer_sum (f : Fixed q X C D A B) (i : Sites m = holes C D)
    (u : positions t ⊆ Xᶜ) :
    (∑ x ∈ outer C D, ft q (A+B) x * appendDet q m t x) = 0 := by
  refine Eq.trans ?_ (f.full m u)
  refine Finset.sum_subset (Finset.subset_univ _) ?_
  intro x _ h
  by_cases a : x ∈ C
  · rw [f.w.plus x a,zero_mul]
  have b : x ∉ D := fun w => h (Finset.mem_sdiff.mpr ⟨w,a⟩)
  have k : x ∈ Sites m := by
    rw [i]
    exact Finset.mem_compl.mpr (fun z => (Finset.mem_union.mp z).elim a b)
  rw [repeated q m t k,mul_zero]

/-- Sum of the appended determinants with a common modulation. -/
abbrev paid (q : C22ProjectiveRoot) (E : Keys)
    (m : CentralFold.TripleJets.Labels) (t : Quartet) (d : F) :=
  ∑ x ∈ E, capWave q (d*x) * appendDet q m t x

/-- Both exponents use the same q and the same ordered row quartet. -/
theorem Fixed.tagged (f : Fixed q X C D A B) (i : Sites m = holes C D)
    (u : positions t ⊆ Xᶜ) :
    paid q (outer C D) m t 1 = paid q (outer C D) m t (-1) := by
  apply sub_eq_zero.mp
  apply mul_left_cancel₀ (mul_ne_zero (by norm_num : (2:ℂ) ≠ 0) f.nonzero)
  rw [mul_zero,paid,paid,← Finset.sum_sub_distrib,Finset.mul_sum]
  refine Eq.trans (Finset.sum_congr rfl ?_) (f.outer_sum i u)
  intro x hx
  rw [f.read hx,one_mul,neg_one_mul]
  ring

end Repeated

end NoSpare

end C22Incidence.EightField

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
