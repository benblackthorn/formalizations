module

public import ConductorDescent.SmallNorm.SignedTen
import ConductorDescent.SmallNorm.SinglePositive
import ConductorDescent.Interval.ShortRows

/-!
# Both signed rows have the same kind of inventory

An eleven-cycle in one completed row forces an eleven-cycle
in the other. Otherwise both rows are built from triangles and
pentagons, with a puncture or a single extra term.
-/

public section

namespace ConductorDescent.SmallNorm.Time.Ten

open Boundary ConductorDescent.Interval

universe u

variable {G : Type u} [Group G] [Fintype G] {k : ℕ} {A B : G → ℂ}

theorem signed_ten_reduction (ho : Odd k) (least : 3 = k.minFac)
    (size : Fintype.card G = 10) (pair : (A, B) ∈ legendrePairs k G)
    (left : rowSum A = -1 ∨ rowSum A = 1) (right : rowSum B = -1 ∨ rowSum B = 1) :
    (ElevenRow k (rowBag A) ∧ ElevenRow k (rowBag B)) ∨
    (ShortRow k (rowBag A) ∧ ShortRow k (rowBag B)) := by
  have swap := swap_pair pair
  rcases signed_row ho least size pair left with h | h <;>
    rcases signed_row ho least size swap right with g | g
  · exact .inl ⟨h, g⟩
  · exact (delete_eleven ho least size pair h g).impossible.elim
  · exact (delete_eleven ho least size swap g h).impossible.elim
  exact .inr ⟨h, g⟩

end ConductorDescent.SmallNorm.Time.Ten
