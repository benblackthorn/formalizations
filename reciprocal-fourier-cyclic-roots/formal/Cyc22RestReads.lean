module

public import Cyc22RestMeasure

/-! Degree-indexed reads of each attainable order. -/

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.TwoDouble.Top

open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
open Seed
open IntegralJet
open Polynomial

attribute [local instance] primeFact

theorem unfold3 (d : ℕ → F) (t : F) :
    view d 3 t = d 0 + d 1*t + d 2*t^2  := by
  simp [view,Finset.sum_range_succ]

theorem unfold4 (d : ℕ → F) (t : F) :
    view d 4 t = d 0 + d 1*t + d 2*t^2 + d 3*t^3  := by
  simp [view,Finset.sum_range_succ]

theorem unfold5 (d : ℕ → F) (t : F) :
    view d 5 t = d 0 + d 1*t + d 2*t^2 + d 3*t^3 + d 4*t^4  := by
  simp [view,Finset.sum_range_succ]

theorem unfold6 (d : ℕ → F) (t : F) :
    view d 6 t = d 0 + d 1*t + d 2*t^2 + d 3*t^3 + d 4*t^4 + d 5*t^5  := by
  simp [view,Finset.sum_range_succ]

theorem unfold7 (d : ℕ → F) (t : F) :
    view d 7 t = d 0 + d 1*t + d 2*t^2 + d 3*t^3 + d 4*t^4 + d 5*t^5 + d 6*t^6  := by
  simp [view,Finset.sum_range_succ]

theorem unfold8 (d : ℕ → F) (t : F) :
    view d 8 t = d 0 + d 1*t + d 2*t^2 + d 3*t^3 + d 4*t^4 + d 5*t^5 + d 6*t^6 + d 7*t^7
       := by
  simp [view,Finset.sum_range_succ]

theorem unfold9 (d : ℕ → F) (t : F) :
    view d 9 t = d 0 + d 1*t + d 2*t^2 + d 3*t^3 + d 4*t^4 + d 5*t^5 + d 6*t^6 + d 7*t^7
      + d 8*t^8  := by
  simp [view,Finset.sum_range_succ]

theorem unfold10 (d : ℕ → F) (t : F) :
    view d 10 t = d 0 + d 1*t + d 2*t^2 + d 3*t^3 + d 4*t^4 + d 5*t^5 + d 6*t^6 + d 7*t^7
      + d 8*t^8 + d 9*t^9  := by
  simp [view,Finset.sum_range_succ]

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.TwoDouble.Top
