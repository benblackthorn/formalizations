module

import ConductorDescent.Interval.Small.ElevenExclusion
import ConductorDescent.Interval.Small.ElevenPositive
public import ConductorDescent.Interval.Small.Descent
import ConductorDescent.SmallNorm.Twelve
import ConductorDescent.Interval.ShortRows

/-!
# Descent at eleven sites when the least prime is five
-/

public section

namespace ConductorDescent.Interval.Small

open Boundary SmallNorm Finset Strict Time Further.Range
open scoped Classical

universe u

variable {k p q r m : ℕ} {G : Type u} [Fintype G] {A B : G → ℂ}
    {X Y : Multiset ℂ} {L : List ℕ}

variable [Group G]

theorem eleven (ko : Odd k) (least : 5 = k.minFac) (n : Fintype.card G = 11) :
    (legendrePairs k G).Nonempty → Assembly.Result k 5 G := by
  refine descent ko least (by omega) (five_through_14 ko least (by omega)) ?_
  intro A B pair sa sb
  have left := row_eleven ko least n pair.1 sa
  have right := row_eleven ko least n pair.2.1 sb
  rcases left with l | l
  · rcases right with r | r
    · exact (no_two_positive ko least n pair l r).elim
    exact (no_negative_eleven ko least n (swap_pair pair) r (.inl l)).elim
  exact (no_negative_eleven ko least n pair l right).elim

end ConductorDescent.Interval.Small
