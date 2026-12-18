module

public import ConductorDescent.Interval.TimeLines

/-!
# Uniqueness and separation of projected cycles
-/

public section

namespace ConductorDescent.Interval.Time

universe u v

open Boundary Finset
open scoped Classical

variable {q r : ℕ} {S T U V : Finset ℂ}

theorem Band.bound (u : Band S q T) : q ≤ S.card :=
  u.2.1.symm.trans_le (card_le_card u.1)

theorem Band.pair (u : Band S q T) (v : Band S r U)
    (qp : q.Prime) (rp : r.Prime) (ne : q ≠ r) :
    q + r ≤ (T ∪ U).card + 1 := by
  have := u.meet v qp rp ne
  have := card_union_add_card_inter T U
  rw [← u.2.1, ← v.2.1]
  omega

theorem Band.room (u : Band S q T) (v : Band S r U)
    (qp : q.Prime) (rp : r.Prime) (ne : q ≠ r) : q + r ≤ S.card + 1 :=
  (u.pair v qp rp ne).trans (Nat.succ_le_succ (card_le_card (union_subset u.1 v.1)))

theorem Band.unique (u : Band S q T) (v : Band S q U) (small : S.card < 2 * q) :
    T = U := by
  apply u.same v
  intro miss
  have cap := card_le_card (union_subset u.1 v.1)
  have eq := card_union_add_card_inter T U
  rw [miss, card_empty, u.2.1, v.2.1] at eq
  omega

theorem Band.unique_with (u : Band S q T) (v : Band S q U) (w : Band S r V)
    (qp : q.Prime) (rp : r.Prime) (ne : q ≠ r) (small : S.card + 2 < 2 * q + r) :
    T = U := by
  apply u.same v
  intro miss
  have low := card_union_add_card_inter T U
  rw [miss, card_empty, u.2.1, v.2.1] at low
  have cap := card_le_card (union_subset (union_subset u.1 v.1) w.1)
  have eq := card_union_add_card_inter (T ∪ U) V
  have bound : ((T ∪ U) ∩ V).card ≤ 2 := by
    rw [union_inter_distrib_right]
    exact (card_union_le _ _).trans (Nat.add_le_add (u.meet w qp rp ne) (v.meet w qp rp ne))
  rw [w.2.1] at eq
  omega

end ConductorDescent.Interval.Time
