module

public import ConductorDescent.Interval.Peak.OnlyAtStart

/-!
# Eliminating the two products when the marks are not both periodic
-/

public section

namespace ConductorDescent.Interval.Peak

open Finset
open scoped Classical

universe u

variable {G : Type u} [Group G] [Fintype G] {p : ℕ}

namespace Rectangle

open scoped Pointwise

variable {K A B C D H J : Finset G} {m h : ℕ}

variable {e f : Edge p G}

theorem no_short (q : Frame p K m H J) (w : Joined e f K)
    (a : Short K m H.card A B) : False := by
  obtain ⟨t,ht,out⟩ := new_move a q w
  obtain ⟨k,s⟩ := first_lag q ht out
  have := first_weight q ht out s w.first
  have := first_weight q ht out s w.second
  have := w.weight k s.1
  have := q.lo
  have := q.card
  omega

theorem no_least_side (lo : 11 ≤ p) (n : Fintype.card G = 4*p-1) (w : Joined e f K)
    (g : ClosedGroup H) (s : Tight K m H B) (small : H.card ≤ B.card)
    (safe : Protected e f) : False := by
  obtain ⟨J,q⟩ := both_periods lo n s g small w safe
  rcases least_proper q w with ⟨A,B,a⟩ | ⟨A,B,a⟩
  · exact no_short q w a
  exact no_short q.flip (turn_join w) a

/-- If all occupied lags have weight p, the short slots of the two incidences
must be on the same side and invariant under a common subgroup of order three. -/
theorem obstruction (lo : 11 ≤ p) (n : Fintype.card G = 4*p-1) (w : Joined e f K)
    (l : Protected e f) (r : Protected (turn e) (turn f)) : False := by
  have c := w.total
  obtain ⟨m,H,B,g,s,small⟩ := least_either (card_pos.mp (show 0 < K.card by omega))
  rcases s with s|s
  · exact no_least_side lo n w g s small l
  exact no_least_side lo n (turn_join w) g s small r

end Rectangle

end ConductorDescent.Interval.Peak
