module

public import Cyc22PaleyEightNoSpareFourSigns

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

namespace FourCut

/-- Difference of the waves at opposite field residues. -/
abbrev sine (q : C22ProjectiveRoot) (j : F) :=
  capWave q j - capWave q (-j)

/-- The row signal at the given *normalized* radius r=a h. -/
abbrev skew (q : C22ProjectiveRoot) (r : F) : Signal :=
  fun x => sine q (5*r)*sine q (3*r*x) - sine q (3*r)*sine q (5*r*x)

theorem sine_neg (q : C22ProjectiveRoot) (k : F) : sine q (-k) = -sine q k := by
  rw [sine,sine,neg_neg,neg_sub]

theorem sine_live (q : C22ProjectiveRoot) {k : F} (h : k ≠ 0) : sine q k ≠ 0 := by
  have v : k ≠ -k := by
    intro e
    apply mul_ne_zero (by decide : (2:F) ≠ 0) h
    linear_combination e
  have e : massAt (spot k) = massAt (spot (-k)) := by
    rw [massAt,pair_spot,pair_spot]
  intro z
  have b : spot (-k) = spot k := by
    symm
    apply (price_exact q (by decide : (1:F) ≠ 0) e).mp
    rw [priceAt,pair_spot,pair_spot,one_mul,one_mul]
    exact sub_eq_zero.mp z
  have d := congrFun b k
  simp [spot,v.symm] at d

theorem skew_zero (q : C22ProjectiveRoot) (r : F) {x : F}
    (h : x ∈ absent) : skew q r x = 0 := by
  simp only [absent,AdjFold.TwoDouble.Seed.less,Finset.mem_insert,Finset.mem_singleton] at h
  rcases h with rfl | rfl | rfl
  · simp [skew,sine]
  · simp only [skew,mul_one]
    ring
  simp only [skew,mul_neg_one,sine_neg]
  ring

theorem joined_wave (q : C22ProjectiveRoot) (k v : F) :
    (∑ x : F, sine q (k*x)*capWave q (v*x)) =
      (if k+v = 0 then 11 else 0) - (if -k+v = 0 then 11 else 0) := by
  have t (x : F) : sine q (k*x)*capWave q (v*x) =
      capWave q (x*(k+v)) - capWave q (x*(-k+v)) := by
    rw [sine,sub_mul,← capWave_add,← capWave_add,
      show k*x+v*x=x*(k+v) by ring,show -(k*x)+v*x=x*(-k+v) by ring]
  simp only [t,Finset.sum_sub_distrib,paired_wave]

theorem skew_ft (q : C22ProjectiveRoot) (r v : F) :
    ft q (skew q r) v =
      sine q (5*r)*((if 3*r+v = 0 then 11 else 0)-(if -(3*r)+v = 0 then 11 else 0))
      - sine q (3*r)*((if 5*r+v = 0 then 11 else 0)-(if -(5*r)+v = 0 then 11 else 0)) := by
  rw [ft_wave]
  simp only [skew]
  conv_lhs =>
    arg 2
    ext x
    rw [sub_mul, mul_assoc, mul_assoc (sine q (3*r))]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, joined_wave, joined_wave]

end FourCut

end NoSpare

end C22Incidence.EightField

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
