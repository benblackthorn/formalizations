module

public import Cyc22PaleySevenFiveFivePowers
public import Cyc22PaleySevenFiveReadM2
public import Cyc22PaleySevenFiveReadM3
public import Cyc22PaleySevenFiveReadM4
public import Cyc22PaleySevenFiveReadM5
public import Cyc22PaleySevenFiveReadM6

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

theorem targetM (P : ℕ → F) (h0 : P 0 = 5)
    (z : ∀ n : ℕ, n ≤ 6 → (west (winding P) point 0).read n = 0) :
    Target P := by
  have e2 := z 2 (by decide)
  rw [readM_2 P h0] at e2
  have h1 : P 1 = 0 := solve_zero (by decide : (32:F) ≠ 0) e2
  have e3 := z 3 (by decide)
  rw [readM_3 P h0 h1] at e3
  have h2 : P 2 = -1 :=
    solve_step (k := -24) (c := 240) (by decide) (by decide) e3
  have e4 := z 4 (by decide)
  rw [readM_4 P h0 h1 h2] at e4
  have h3 : P 3 = 0 := solve_zero (by decide : (-32:F) ≠ 0) e4
  have e5 := z 5 (by decide)
  rw [readM_5 P h0 h1 h2 h3] at e5
  have h4 : P 4 = 1 :=
    solve_step (k := 80) (c := 1460) (by decide) (by decide) e5
  have e6 := z 6 (by decide)
  rw [readM_6 P h0 h1 h2 h3 h4] at e6
  have h5 : P 5 = 0 := solve_zero (by decide : (-336:F) ≠ 0) e6
  exact ⟨h1,h2,h3,h4,h5⟩

end FiveSide

end C22Incidence.SevenField

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
