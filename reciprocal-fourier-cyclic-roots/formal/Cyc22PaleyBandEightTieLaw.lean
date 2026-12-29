module

import Cyc22IntegralDual
public import Cyc22PaleyBandEightTieCenterOrder

public section

open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandSeven.Parity
  renaming panel_of_card → panel_order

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

/-- The same signed unknown governs every order, with the true minus
layer N, not a fresh or unsigned four-key choice per order. -/
structure Law (p : Panel) (h : Three) (N : Keys) : Prop where
  zero : tide h N 0 = 0
  one : p.total*tide h N 1 = 0
  two : h2 p*tide h N 2 = 0
  three : h3 p*(tide h N 3-h.second*tide h N 1)+6*qb p*h.second*tide h N 1 = 0
  center : p.total = 0 → tide h N 2 = 0 ∧
    qb p*(tide h N 3-7*h.second*tide h N 1)=0 ∧
    ((qa p)^2-qc p)*tide h N 4+(3*(qa p)^2+qc p)*h.product*tide h N 1 = 0

theorem actual_law {p : Panel} {h : Three} {N : Keys} {q : C22ProjectiveRoot}
    (hn : 0 ∉ p.points) (hs : h.total = 0) (g : Circuit q p.points h.sites N) :
    Law p h N := by
  obtain ⟨u⟩ := integral_dual p.points
  obtain ⟨b,v,P⟩ := recover_inlet p.card h.card g u
  refine ⟨tie_zeroth P hs,tie_first_order P hs,tie_second_order P hs,
    tie_third_order P hs,?_⟩
  intro hz
  have h₂ := tie_center_second P hs hz (qlive hn hz).2
  exact ⟨h₂,tie_centered_third P hs hz,tie_center_fourth P hs hz h₂⟩

end SevenFour

end BandEight

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
