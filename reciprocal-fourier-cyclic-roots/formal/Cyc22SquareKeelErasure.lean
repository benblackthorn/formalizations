module

public import Cyc22SquareKeelEffective

public section

open scoped BigOperators

namespace Cyc22.Rect

open Shared93 Shared93.Dual Shared93.Orbit Shared93.Jet GapThree GapTwo

open GapTwo.LocalRoute

open scoped Classical

namespace Grading

namespace Regular

open Cyc22.LengthInterface

namespace Keel

open Cyc22.Eleven.Fixture.Transport

attribute [local instance] Legendre.Kary.Signed.C22PrimeNewton.primeFact

namespace Pair

open _root_.Cyc22.Rect.Grading.Regular.Singleton Singleton.Panel Singleton.Panel.Parade
open Lag.Five Beacon

theorem drop_nine {q : ℂ} {U V : Shore} {y : Site} {w : Site → ℂ}
    (size : U.card=9) (hit : y∈U) (nz : w y≠0)
    (law : ∀ j : ↥V,(∑ i∈U,w i*addr q i j.val)=0) :
    (block q U V).rank<9 := by
  rw [←erased_factor hit nz law]
  have h := (Matrix.rank_mul_le_left (rowPlan U y w) (block q (U.erase y) V)).trans
    (Matrix.rank_le_card_width _)
  have d : Fintype.card ↥(U.erase y)=8 := by
    rw [Fintype.card_coe, Finset.card_erase_of_mem hit, size]
  rw [d] at h
  exact Nat.lt_succ_of_le h

end Pair

end Keel

end Regular

end Grading

end Cyc22.Rect
