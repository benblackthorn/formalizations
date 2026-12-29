module

public import Cyc22SquareOpening

public section

open scoped BigOperators

namespace Cyc22.Rect

open Shared93 Shared93.Dual Shared93.Orbit Shared93.Jet GapThree GapTwo

open GapTwo.LocalRoute

open scoped Classical

namespace Grading

namespace Regular

open Cyc22.LengthInterface

theorem width_cards {m : ℕ} {p : Cell} (h : p ∈ admitted m m) :
    p.1.card=m ∧ p.2.card=m := by
  obtain ⟨d,a⟩ := (selected_original m p).mp h
  exact ⟨a,((selected_iff p).mp d).1.symm.trans a⟩

theorem at_square (q : ℂ) {m : ℕ} {p : Cell} (h : p ∈ admitted m m) :
    Orbit.signed q p=(m:ℤ)-((block q p.1 p.2).rank:ℤ) := by
  obtain ⟨a,b⟩ := width_cards h
  rw [Orbit.signed_eq,a,b,min_self,←two_mul,pow_mul]
  norm_num

/-- Admitted square cells whose block has rank below the side length. -/
@[expose] noncomputable def positive (q : ℂ) (m : ℕ) : Finset Cell :=
  (admitted m m).filter (fun p => (block q p.1 p.2).rank<m)

theorem no_loss (q : ℂ) {m : ℕ} {p : Cell} (h : p ∈ admitted m m)
    (notin : p ∉ positive q m) : Orbit.signed q p=0 := by
  have b : (block q p.1 p.2).rank≤p.2.card := by
    simpa using Matrix.rank_le_card_width (block q p.1 p.2)
  have y := (width_cards h).2
  have v : ¬(block q p.1 p.2).rank<m :=
    fun t => notin (Finset.mem_filter.mpr ⟨h,t⟩)
  have e : (block q p.1 p.2).rank=m := le_antisymm (y ▸ b) (Nat.le_of_not_gt v)
  rw [at_square q h,e,sub_self]

end Regular

end Grading

end Cyc22.Rect
