module

public import Cyc22PaleyEightNoSpareThreeJet

import Mathlib.Data.ZMod.Basic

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

namespace ThreeCut

open FiveCut FourCut

open CentralFold.QuadJets.Seven.Sixth

theorem zero_exp : exponential 0 = 1 := by
  rw [exponential,packet,Finset.sum_eq_single_of_mem 0 (by decide)]
  · simp
  intro i _ hi
  simp [zero_pow hi]

/-- Selected coefficient of the product of two Schur packets. -/
abbrev mix (A B C D : Triple) (n : ℕ) :=
  (packet (schur A C) * packet (schur B D)).coeff n

/-- Symmetry of the mixed coefficients through order six under exchange of the final pair. -/
abbrev centeredRead (A B C D : Triple) :=
  ∀ n, n ≤ 6 → mix A B C D n = mix A B D C n

theorem read_centered {x y : Quartet} {m : CentralFold.TripleJets.Labels} {v w : F}
    (h : Readings x y m v w) (a : mean (slots x) = 0) (b : mean (slots y) = 0) :
    centeredRead (datum (slots x)) (datum (slots y))
      (datum (border m v)) (datum (border m w)) := by
  intro n hn
  simpa only [mix,strip,termAt,a,b,mul_zero,zero_exp,one_mul] using h n hn

theorem mix2 (A B C D : Triple) :
    mix A B C D 2 = 7*A.q*C.q + 7*B.q*D.q := by
  rw [mix,Polynomial.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add,
    show 2-0=2 by rfl,
    show 2-1=1 by rfl,
    show 2-2=0 by rfl]
  simp (disch := decide) only [packet_get,schur]
  ring

theorem mix3 (A B C D : Triple) :
    mix A B C D 3 = 4*A.u*C.u + 4*B.u*D.u := by
  rw [mix,Polynomial.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add,
    show 3-0=3 by rfl,
    show 3-1=2 by rfl,
    show 3-2=1 by rfl,
    show 3-3=0 by rfl]
  simp (disch := decide) only [packet_get,schur]
  ring

theorem mix5 (A B C D : Triple) :
    mix A B C D 5 =
      9*A.q*A.u*C.q*C.u + 9*B.q*B.u*D.q*D.u +
      (7*A.q*C.q)*(4*B.u*D.u) + (4*A.u*C.u)*(7*B.q*D.q) := by
  rw [mix,Polynomial.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add,
    show 5-0=5 by rfl,
    show 5-1=4 by rfl,
    show 5-2=3 by rfl,
    show 5-3=2 by rfl,
    show 5-4=1 by rfl,
    show 5-5=0 by rfl]
  simp (disch := decide) only [packet_get,schur]
  ring

end ThreeCut

end NoSpare

end C22Incidence.EightField

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
