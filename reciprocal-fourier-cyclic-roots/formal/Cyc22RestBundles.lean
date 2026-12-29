module

public import Cyc22RestBoardLift

/-! Recover the actual normal bundles, including both constant coordinates. -/

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.TwoDouble.Top

open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
open Seed
open IntegralJet
open Polynomial

attribute [local instance] primeFact

variable {U V : Keys}

/-- Weights of the larger block from its integral dual data. -/
@[expose] noncomputable def majW (u : IntegralDual U) (w : Fin 8 → F[X]) : Weights
  | 0 => adjust u 0 5 (w 0)
  | 1 => adjust u 1 5 (w 1)
  | 2 => adjust u 2 5 (w 2)
  | 3 => adjust u 3 5 (w 3)
  | 4 => adjust u 4 5 (w 4)
  | 5 => adjust u 5 5 (w 5)
  | _ => 0

/-- Weights of the smaller block with a common polynomial factor. -/
@[expose] noncomputable def minW (v : IntegralDual V) (d : F[X])
    (w : Fin 8 → F[X]) : Weights
  | 0 => adjust v 0 5 (w 6)
  | 1 => adjust v 1 5 (w 7)
  | 2 => adjust v 2 5 d
  | _ => 0

theorem maj_sum (u : IntegralDual U) (h : U.card = 6)
    (w : Fin 8 → F[X]) (z : F) :
    bundle u (majW u w) z = unitFactor^5 *
      (atInt parameter (row u 0 z)*w 0 + atInt parameter (row u 1 z)*w 1 +
       atInt parameter (row u 2 z)*w 2 + atInt parameter (row u 3 z)*w 3 +
       atInt parameter (row u 4 z)*w 4 + atInt parameter (row u 5 z)*w 5) := by
  unfold bundle
  rw [h]
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add,majW]
  rw [adjust_row u (r := 0) (height := 5) (by decide) (by decide),
    adjust_row u (r := 1) (height := 5) (by decide) (by decide),
    adjust_row u (r := 2) (height := 5) (by decide) (by decide),
    adjust_row u (r := 3) (height := 5) (by decide) (by decide),
    adjust_row u (r := 4) (height := 5) (by decide) (by decide),
    adjust_row u (r := 5) (height := 5) (by decide) (by decide)]
  ring

theorem min_sum (v : IntegralDual V) (h : V.card = 3) (d : F[X])
    (w : Fin 8 → F[X]) (z : F) :
    bundle v (minW v d w) z = unitFactor^5 *
      (atInt parameter (row v 0 z)*w 6 + atInt parameter (row v 1 z)*w 7 +
       atInt parameter (row v 2 z)*d) := by
  unfold bundle
  rw [h]
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add,minW]
  rw [adjust_row v (r := 0) (height := 5) (by decide) (by decide),
    adjust_row v (r := 1) (height := 5) (by decide) (by decide),
    adjust_row v (r := 2) (height := 5) (by decide) (by decide)]
  ring

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.TwoDouble.Top
