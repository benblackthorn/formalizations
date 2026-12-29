module

public import Cyc22ReverseSynthesis
public import Cyc22PaleyEightNoSpareFourRoots

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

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

open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Reverse.Mirror
  (portion)

/-- Restriction of the row signal by zero outside the chosen subset. -/
abbrev restrictRows := @portion

theorem restrict_mem (Y : Keys) (S : Signal) : Within Y (restrictRows Y S) := by
  intro x h
  exact Classical.byContradiction fun e => h (ite_eq_right e)

theorem restrict_ft (q : C22ProjectiveRoot) (Y : Keys) (S : Signal) (d : F) :
    ft q (restrictRows Y S) d = ∑ x ∈ Y, S x * capWave q (d*x) := by
  rw [ft_wave]
  calc
    _ = ∑ x ∈ Y, restrictRows Y S x * capWave q (d*x) := by
          symm
          apply Finset.sum_subset (Finset.subset_univ _)
          intro x _ hx
          rw [restrictRows,portion,ite_eq_right hx,zero_mul]
    _ = _ := Finset.sum_congr rfl fun x hx => by rw [restrictRows,portion,ite_eq_left hx]

theorem mark_sum (q : C22ProjectiveRoot) {r : F} (hr : r ≠ 0)
    {u k : F} (a : u+k ≠ 0) (p : (u+k)^5 = (u-k)^5) :
    (∑ x ∈ rightSet, sine q (k*r*x) * capWave q (u*r*x)) =
      -(sine q (k*r) * capWave q (u*r)) := by
  apply matched_orbit
  · rw [← add_mul]
    exact mul_ne_zero a hr
  rw [← add_mul,← sub_mul,mul_pow,mul_pow,p]

theorem odd_read (q : C22ProjectiveRoot) {r : F} (hr : r ≠ 0)
    {u : F} (hu : u = 1 ∨ u = -1) :
    ft q (restrictRows rightSet (skew q r)) (u*r) = 0 := by
  have a : u+3 ≠ 0 ∧ (u+3)^5 = (u-3)^5 :=
    by rcases hu with rfl | rfl <;> decide
  have b : u+5 ≠ 0 ∧ (u+5)^5 = (u-5)^5 :=
    by rcases hu with rfl | rfl <;> decide
  rw [restrict_ft]
  simp only [skew]
  conv_lhs =>
    arg 2
    ext x
    rw [sub_mul, mul_assoc, mul_assoc (sine q (3*r))]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  rw [mark_sum q hr a.1 a.2,mark_sum q hr b.1 b.2]
  ring

theorem odd_signed (q : C22ProjectiveRoot) {r : F} (hr : r ≠ 0) :
    Zeros (marks r) (ft q (restrictRows rightSet (skew q r))) := by
  intro d hd
  simp only [marks,BandEight.SevenSix.dyad,Finset.mem_insert,Finset.mem_singleton] at hd
  rcases hd with rfl | rfl
  · simpa using odd_read q hr (u := 1) (Or.inl rfl)
  simpa using odd_read q hr (u := -1) (Or.inr rfl)

end FourCut

end NoSpare

end C22Incidence.EightField

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
