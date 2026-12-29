module

import Cyc22PaleyEightNoSpareCommon
public import Cyc22PaleyEightNoSpareRepeatSites

public section

open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.SixField
  renaming normD → wing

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

theorem Fixed.line (f : Fixed q X C D A B) :
    B (-1) = -B 1 := by
  obtain ⟨p,r⟩ := f.both
  rw [ft_add,Pi.add_apply] at p
  rw [ft_sub,Pi.sub_apply] at r
  have k : ft q B 0 = 0 := by linear_combination p / 2 - r / 2
  have a := shared_ratio (q := q) (t := 1) (k := -1) f.w.right
    (by decide) k
  simpa only [zero_mul,sub_zero,capWave_zero,mul_one] using a

theorem Fixed.nonzero (f : Fixed q X C D A B) : B 1 ≠ 0 := by
  intro a
  have b : B = 0 := by
    funext i
    by_contra h
    have g := f.w.right i h
    simp only [wing,Finset.mem_insert,Finset.mem_singleton] at g
    rcases g with rfl | rfl
    · exact h a
    exact h (by rw [f.line,a,neg_zero]; rfl)
  have w : Zeros (C ∪ D) (ft q A) := by
    intro x hx
    rcases Finset.mem_union.mp hx with u | v
    · simpa only [b,add_zero] using f.w.plus x u
    simpa only [b,sub_zero] using f.w.minus x v
  exact f.w.nontrivial ⟨prime_cut f.w.left w (by rw [f.x,f.cover]; decide),b⟩

/-- Both signed equations at 0 determine the subtraction in this
formula. The coefficient 2 is attached to the same physical signal. -/
theorem Fixed.read (f : Fixed q X C D A B) {t : F} (e : t ∈ outer C D) :
    ft q (A+B) t = (2*B 1)*(capWave q t - capWave q (-t)) := by
  have p := f.w.minus t (Finset.mem_sdiff.mp e).1
  rw [ft_sub,Pi.sub_apply] at p
  rw [ft_add,Pi.add_apply,sub_eq_zero.mp p,two_at q (t := 1) (k := -1) f.w.right
    (by decide),f.line,mul_one,mul_neg,mul_one]
  ring

end Repeated

end NoSpare

end C22Incidence.EightField

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
