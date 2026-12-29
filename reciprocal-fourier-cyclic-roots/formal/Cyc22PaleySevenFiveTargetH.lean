module

public import Cyc22PaleySevenFiveFivePowers
public import Cyc22PaleySevenFiveReadH2
public import Cyc22PaleySevenFiveReadH3
public import Cyc22PaleySevenFiveReadH4
public import Cyc22PaleySevenFiveReadH5
public import Cyc22PaleySevenFiveReadH6

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

noncomputable section

namespace C22Incidence.SevenField

namespace FiveSide

theorem targetH (P : ℕ → F) (h0 : P 0 = 5)
    (z : ∀ n : ℕ, n ≤ 6 → (freeTest (winding P) point).read n = 0) :
    Target P := by
  have e2 := z 2 (by decide)
  rw [readH_2 P h0] at e2
  have h1 : P 1 = 0 := solve_zero (by decide : (-2304:F) ≠ 0) e2
  have e3 := z 3 (by decide)
  rw [readH_3 P h0 h1] at e3
  have h2 : P 2 = -1 :=
    solve_step (k := 2016) (c := -20160) (by decide) (by decide) (by
      rw [← sub_eq_add_neg]; exact e3)
  have e4 := z 4 (by decide)
  rw [readH_4 P h0 h1 h2] at e4
  have h3 : P 3 = 0 := solve_zero (by decide : (3456:F) ≠ 0) e4
  have e5 := z 5 (by decide)
  rw [readH_5 P h0 h1 h2 h3] at e5
  have h4 : P 4 = 1 :=
    solve_step (k := -10080) (c := -248640) (by decide) (by decide) (by
      rw [← sub_eq_add_neg]; exact e5)
  have e6 := z 6 (by decide)
  rw [readH_6 P h0 h1 h2 h3 h4] at e6
  have h5 : P 5 = 0 := solve_zero (by decide : (9792:F) ≠ 0) e6
  exact ⟨h1,h2,h3,h4,h5⟩

end FiveSide

end C22Incidence.SevenField

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
