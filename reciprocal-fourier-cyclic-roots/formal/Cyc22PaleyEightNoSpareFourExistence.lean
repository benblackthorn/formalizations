module

public import Cyc22PaleyEightNoSpareFourLiteral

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

namespace FourCut

theorem split_wave (q : C22ProjectiveRoot) (r : F) :
    restrictRows leftSet (skew q r) + restrictRows rightSet (skew q r) = skew q r := by
  funext x
  rw [Pi.add_apply]
  unfold restrictRows AdjFold.Reverse.Mirror.portion
  by_cases h : x ∈ leftSet
  · rw [ite_eq_left h,ite_eq_right (Finset.disjoint_left.mp apart h),add_zero]
  rw [ite_eq_right h,zero_add]
  by_cases k : x ∈ rightSet
  · rw [ite_eq_left k]
  have z : x ∈ absent := by
    rw [← absent_keys,missing,Finset.mem_compl,Finset.mem_union]
    exact fun m => m.elim h k
  rw [ite_eq_right k,skew_zero q r z]

/-- A nonzero same-q relation on every normalized radius. -/
theorem construct (q : C22ProjectiveRoot) {r : F} (hr : r ≠ 0) :
    Holds q leftSet rightSet (holes r)ᶜ (marks r) := by
  let A := restrictRows leftSet (skew q r)
  let B := restrictRows rightSet (skew q r)
  have s : A+B = skew q r := split_wave _ _
  have p : Zeros (holes r)ᶜ (ft q (A+B)) := by rw [s]; exact skew_zeros _ _
  refine ⟨A,B,restrict_mem _ _,restrict_mem _ _,p,?_,?_⟩
  · intro d hd
    have e := p d (mark_inside hr hd)
    have b : ft q B d = 0 := odd_signed q hr d hd
    rw [ft_add,Pi.add_apply,b,add_zero] at e
    rw [ft_sub,Pi.sub_apply,b,sub_zero,e]
  rintro ⟨a,b⟩
  exact skew_not_zero q hr (s.symm.trans (by rw [a,b,add_zero]))

theorem pull_classification {q : C22ProjectiveRoot} {X Y C D : Keys}
    (f : Frame X Y C D) :
    Holds q X Y C D ↔ ∃ (k : Chart) (r : F), r ≠ 0 ∧
      X = sendKeys k.row leftSet ∧ Y = sendKeys k.row rightSet ∧
      C = sendKeys k.col (holes r)ᶜ ∧ D = sendKeys k.col (marks r) := by
  constructor
  · intro h
    obtain ⟨k,n⟩ := f.normalize
    have t := k.holds_iff.mpr h
    obtain ⟨a,b⟩ := n.rows t
    obtain ⟨r,hr,c,d⟩ := n.freqs t
    refine ⟨k,r,hr,?_,?_,?_,?_⟩
    · rw [← a,send_pull]
    · rw [← b,send_pull]
    · rw [← c,compl_compl,send_pull]
    rw [← d,send_pull]
  rintro ⟨k,r,hr,rfl,rfl,rfl,rfl⟩
  apply k.holds_iff.mp
  simp only [pull_send]
  exact construct q hr

end FourCut

end NoSpare

end C22Incidence.EightField

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
