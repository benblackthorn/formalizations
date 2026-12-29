module

public import Cyc22PaleySevenFiveFivePowers
public import Cyc22PaleySevenFiveReadX42
public import Cyc22PaleySevenFiveReadX43
public import Cyc22PaleySevenFiveReadY43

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

theorem exclude4 (P : ℕ → F) (h0 : P 0 = 5)
    (z : ∀ n : ℕ, n ≤ 6 → (commonBlock (winding P) point 4).read n = 0)
    (w : ∀ n : ℕ, n ≤ 6 → (closeFour (winding P) point).read n = 0) : False := by
  have e2 := z 2 (by decide)
  rw [readX4_2 P h0] at e2
  have h1 : P 1 = 0 := solve_zero (by decide : (1280:F) ≠ 0) e2
  have e3 := z 3 (by decide)
  rw [readX4_3 P h0 h1] at e3
  have h2 : P 2 = 9 :=
    solve_step (k := -1920) (c := 38400) (by decide) (by decide) e3
  have he := w 3 (by decide)
  rw [readY4_3 P h0 h1,h2] at he
  revert he
  decide

end FiveSide

end C22Incidence.SevenField

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
