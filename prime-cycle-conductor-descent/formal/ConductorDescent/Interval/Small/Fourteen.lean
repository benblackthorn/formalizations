module

public import ConductorDescent.Interval.Small.FourteenRows
import ConductorDescent.Interval.Small.ThreeFives
import ConductorDescent.Interval.ShortRows
import ConductorDescent.SmallNorm.Twelve

/-!
# Descent at fourteen sites
-/

public section

namespace ConductorDescent.Interval.Small

open Boundary SmallNorm Finset Strict Time
open scoped Classical

universe u

variable {k p q r m : ℕ} {G : Type u} [Fintype G] {A B : G → ℂ}
    {X Y : Multiset ℂ} {L : List ℕ}

variable [Group G]

theorem fourteen (ko : Odd k) (least : 5 = k.minFac) (n : Fintype.card G = 14) :
    (legendrePairs k G).Nonempty → Assembly.Result k 5 G := by
  refine descent ko least (by omega) (five_through_14 ko least (by omega)) ?_
  intro A B pair sa sb
  obtain ⟨l, row, left⟩ := fourteen_row ko least n pair sa sb
  obtain ⟨r, other, right⟩ := fourteen_row ko least n (swap_pair pair) sb sa
  have h := Signs.three_fives ko.pos.ne' least.le n pair.1 pair.2.1 row other
    (fourteen_lags ko least n pair left right)
  exact ⟨5, 3, by decide, least.symm ▸ Nat.minFac_dvd k, by omega,
    ⟨h.1, h.2, pair.2.2⟩, l, r⟩

end ConductorDescent.Interval.Small
