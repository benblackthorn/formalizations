module

public import ConductorDescent.Interval.TimeOutside
import ConductorDescent.SmallNorm.UniqueEdge

/-!
# A unique directed edge on the thirteen-cycle

At least ten directed edges must supply the nonidentity
labels of the eleven-cycle. At most fourteen edges remain
for at least eleven different nonidentity labels.
-/

public section

namespace ConductorDescent.Interval.Time

universe u v

open Boundary Finset
open scoped Classical

open SmallNorm

variable {I : Type u} {S T U : Finset ℂ}

private theorem erase_size (T : Finset ℂ) : T.card ≤ (T.erase 1).card + 1 := by
  refine (card_le_card (show T ⊆ insert 1 (T.erase 1) from ?_)).trans (card_insert_le _ _)
  intro x hx
  by_cases eq : x = 1
  · exact mem_insert.mpr (.inl eq)
  exact mem_insert.mpr (.inr (mem_erase.mpr ⟨eq, hx⟩))

theorem unique_thirteen (eleven : Band S 11 T) (thirteen : Band S 13 U)
    (D : Finset I) (f : I → ℂ) (bound : D.card ≤ 24) (cover : S ⊆ insert 1 (D.image f)) :
    ∃ c ∈ U, c ≠ 1 ∧ c ∉ T ∧ ∃ e ∈ D, f e = c ∧ ∀ d ∈ D, f d = c → d = e := by
  have use (z : ℂ) (hz : z ∈ S) (ne : z ≠ 1) :=
    (mem_insert.mp (cover hz)).resolve_left ne
  have first : T.erase 1 ⊆ (D.filter fun e => f e ∈ T).image f := by
    intro z hz
    obtain ⟨ne, mem⟩ := mem_erase.mp hz
    obtain ⟨e, he, rfl⟩ := mem_image.mp (use z (eleven.1 mem) ne)
    exact mem_image.mpr ⟨e, mem_filter.mpr ⟨he, mem⟩, rfl⟩
  let E := D.filter fun e => f e ∉ T
  have second : (U \ T).erase 1 ⊆ E.image f := by
    intro z hz
    obtain ⟨ne, mem⟩ := mem_erase.mp hz
    obtain ⟨sub, miss⟩ := mem_sdiff.mp mem
    obtain ⟨e, he, rfl⟩ := mem_image.mp (use z (thirteen.1 sub) ne)
    exact mem_image.mpr ⟨e, mem_filter.mpr ⟨he, miss⟩, rfl⟩
  have low := (card_le_card first).trans card_image_le
  have cap : (D.filter fun e => f e ∈ T).card + E.card = D.card :=
    card_filter_add_card_filter_not _
  have enough : E.card + (∅ : Finset I).card < 2 * ((U \ T).erase 1).card := by
    have := erase_size T
    have := erase_size (U \ T)
    have := thirteen.meet eleven (by decide) (by decide) (by decide)
    have := thirteen.2.1
    have := eleven.2.1
    rw [card_empty]
    have := card_sdiff_add_card_inter U T
    omega
  obtain ⟨c, hc, e, he, _, eq, one⟩ := light_fiber E ∅ f second enough
  obtain ⟨ne, mem⟩ := mem_erase.mp hc
  obtain ⟨sub, miss⟩ := mem_sdiff.mp mem
  exact ⟨c, sub, ne, miss, e, (mem_filter.mp he).1, eq, fun d hd h =>
    one d (mem_filter.mpr ⟨hd, h ▸ miss⟩) h⟩

end ConductorDescent.Interval.Time
