module

public import ConductorDescent.Interval.Small.SingleRows
import ConductorDescent.SmallNorm.Six
import ConductorDescent.SmallNorm.SixLags

/-!
# Descent at six sites when the least prime is three
-/

public section

namespace ConductorDescent.Interval.Small

open Boundary SmallNorm
open scoped Classical

universe u

variable {k p q r m : ℕ} {G : Type u} [Fintype G] {A B : G → ℂ}
    {X Y : Multiset ℂ} {L : List ℕ}

variable [Group G]

theorem six (ko : Odd k) (least : 3 = k.minFac) (n : Fintype.card G = 6) :
    (legendrePairs k G).Nonempty → Assembly.Result k 3 G :=
  early ko least (by decide) (by omega) ⟨3, by omega⟩ (by omega) (by omega)
    (nonzero_through_seven ko least (by omega)) (six_lags ko least n)

end ConductorDescent.Interval.Small
