module

import ConductorDescent.Interval.Realization
public import ConductorDescent.Interval.Upper.TripleExtract
import ConductorDescent.Interval.Upper.FortySix
public import ConductorDescent.Interval.Upper.NoPositive
import ConductorDescent.Interval.ShortRows

/-!
# From mixed triples to the three exceptional orders
-/

public section

namespace ConductorDescent.Interval.Upper

open Boundary Further.Range Assembly

universe u

variable {k p r q h j : ℕ} {G : Type u} [Fintype G] {A B : G → ℂ}
  {X Y : Multiset ℂ}

theorem Triple.single (w : Triple k A) (h : w.q = w.r ∧ w.r = w.s) :
    SameLength k A := by
  have whole : Uniform k w.q (cycleBag w.q w.a + (cycleBag w.r w.c + cycleBag w.s w.d)) := by
    refine LengthCycles.cons (P := (· = w.q)) _ _ w.qp w.qd w.ha rfl
      (.cons _ _ w.rp w.rd w.hc h.1.symm ?_)
    simpa using (LengthCycles.cons (P := (· = w.q)) w.s w.d w.sp w.sd w.hd
      (h.1.trans h.2).symm .nil)
  refine ⟨w.q, w.qp, w.qd, ?_⟩
  rcases w.layout with ⟨_, neg, pick, eq⟩ | ⟨_, pos, pick, eq⟩
  · refine .inl ⟨neg, ?_⟩
    rw [Interval.Assembly.completed, ← Multiset.singleton_add, eq, ← add_assoc, ← pick]
    exact whole
  refine .inr ⟨pos, _, eq, ?_⟩
  rw [pick]
  exact whole

variable [Group G]

theorem common_if_large (b : Bounds k p G) (pair : (A, B) ∈ legendrePairs k G)
    (odd : Odd (Fintype.card G + 1)) (hi : 3 * p ≤ Fintype.card G + 1)
    (sa : rowSum A = -1 ∨ rowSum A = 1) (sb : rowSum B = -1 ∨ rowSum B = 1)
    (one : Dominant A ∨ Dominant B) : Agreed k A B := by
  have lt := strict_length b odd
  exact common_of_regular b pair odd
    (regular_of_four b pair.1 (large_limits b pair lt hi one))
    (regular_of_four b pair.2.1 (large_limits b (swap_pair pair) lt hi one.symm)) sa sb

/-- Either one length suffices, or we must handle a mixed triple
at one of the orders 34, 36 and 38. -/
theorem Triple.resolve (b : Bounds k p G) (pair : (A, B) ∈ legendrePairs k G)
    (lt : Fintype.card G + 1 < 4 * p) (small : p < 17)
    (w : Triple k A) (v : Triple k B) :
    SameLength k A ∨ (p = 11 ∧ (Fintype.card G = 34 ∨ Fintype.card G = 36 ∨
      Fintype.card G = 38) ∧ ¬(w.q = w.r ∧ w.r = w.s)) := by
  by_cases eq : w.q = w.r ∧ w.r = w.s
  · exact .inl (w.single eq)
  rcases alternative b pair.1 lt small (at_most_six b pair lt) w eq with
    ⟨rfl, n, _⟩ | ⟨h, _, _, _, n⟩
  · exact (no_forty_six b pair n w v).elim
  exact .inr ⟨h, by omega, eq⟩

end ConductorDescent.Interval.Upper
