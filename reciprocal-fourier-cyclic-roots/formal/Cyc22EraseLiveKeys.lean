module

import Cyc22EraseSquareRoom
public import Cyc22EraseLiveSeats

public section

noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.LiveTwo
open scoped BigOperators Classical
open Split (layer in_layer tag)

variable {R C : Finset G}

theorem key_mem_layer (D : Finset G) (b : Bool) (k : K11) :
    k ∈ layer D b ↔ tag b k ∈ D :=
  in_layer D b k

/-- Odd row layer with between three and five keys. -/
@[expose] def Wide (R : Finset G) : Prop :=
  3 ≤ (layer R true).card ∧ (layer R true).card ≤ 5

/-- Odd row keys with the zero position removed. -/
@[expose] def rowKeys (R : Finset G) : Finset K11 := (layer R true).erase 0

/-- Complement of the even column layer. -/
@[expose] def holes (C : Finset G) : Finset K11 := (layer C false)ᶜ

theorem crossed (r : PivotRows R) (k : K11) :
    ((k ∈ layer R false ∧ k ∈ layer R true) ↔ k = 0) ∧
    ((k ∉ layer R false ∧ k ∉ layer R true) ↔ k = 1) := by
  have e : k ∈ Split.paired R ↔ k = 0 := by erw [r.1, Finset.mem_singleton]; exact Iff.rfl
  have f : k ∈ Split.paired Rᶜ ↔ k = 1 := by erw [r.2, Finset.mem_singleton]; exact Iff.rfl
  erw [Split.paired, Split.vacant, Finset.mem_inter] at e f
  erw [in_layer,in_layer,Finset.mem_compl,Finset.mem_compl] at f
  erw [in_layer,in_layer] at e
  erw [in_layer,in_layer]
  exact ⟨e,f⟩

theorem row_rule (r : PivotRows R) (k : K11) :
    (k ∈ layer R true ↔ k = 0 ∨ k ∈ rowKeys R) ∧
    (k ∈ layer R false ↔ ¬(k = 1 ∨ k ∈ rowKeys R)) := by
  obtain ⟨both, none⟩ := crossed r k
  erw [rowKeys, Finset.mem_erase]
  constructor
  · constructor
    · intro hi
      by_cases e : k = 0
      · exact Or.inl e
      · exact Or.inr ⟨e,hi⟩
    · rintro (e | h)
      · exact (both.mpr e).2
      · exact h.2
  · constructor
    · rintro h (e | g)
      · exact (none.mpr e).1 h
      · exact g.1 (both.mp ⟨h,g.2⟩)
    · intro no
      by_contra off
      by_cases right : k ∈ layer R true
      · exact no (Or.inr ⟨fun e => off (both.mpr e).1, right⟩)
      · exact no (Or.inl (none.mp ⟨off,right⟩))

theorem row_size (w : Wide R) (r : PivotRows R) :
    2 ≤ (rowKeys R).card ∧ (rowKeys R).card ≤ 4 ∧ 0 ∉ rowKeys R ∧ 1 ∉ rowKeys R := by
  have on := ((crossed r 0).1.mpr rfl).2
  have off := ((crossed r 1).2.mpr rfl).2
  obtain ⟨lo,hi⟩ := w
  refine ⟨?_, ?_, ?_, ?_⟩
  · erw [rowKeys, Finset.card_erase_of_mem on]
    exact Nat.sub_le_sub_right lo 1
  · erw [rowKeys, Finset.card_erase_of_mem on]
    exact Nat.sub_le_sub_right hi 1
  · exact fun h => (Finset.mem_erase.mp h).1 rfl
  · exact fun h => off (Finset.mem_erase.mp h).2

theorem hole_size (cv : C.card = 11) (c : Columns C) :
    (holes C).card = 2 ∧ 0 ∉ holes C ∧ 1 ∉ holes C := by
  have e : holes C = layer Cᶜ false := by
    ext k
    erw [holes, Finset.mem_compl, in_layer, in_layer, Finset.mem_compl]
  have inside : ∀ k : K11, k ∈ ({0,1} : Finset K11) → k ∉ holes C := by
    intro k hk
    have hit : k ∈ Split.paired C := by rw [c.2]; exact hk
    erw [Split.paired, Split.vacant, Finset.mem_inter] at hit
    exact fun miss => (Finset.mem_compl.mp miss) hit.1
  refine ⟨?_,inside 0 (by decide),inside 1 (by decide)⟩
  rw [e]
  have equal : (layer Cᶜ false).card = (layer C true).card := (size_eleven cv).2.2 true
  erw [equal, c.1]
  decide

private theorem digit (b : Bool) :
    ∀ x : K11, ((tag b x).val % 2 = 1 ↔ b = true) ∧
      ((tag b x).val : K11) = x := by
  cases b <;> decide

private theorem by_layers (S T : Finset G)
    (same : ∀ (b : Bool) (k : K11), k ∈ layer S b ↔ k ∈ layer T b) : S = T := by
  ext j
  have read := same (Split.peel j).1 (Split.peel j).2
  erw [in_layer, in_layer, Split.tag_peel] at read
  exact read

theorem read_pair (r : PivotRows R) (c : Columns C) (i : Narrow.Index)
    (rows : rowKeys R = Narrow.M i) (cols : holes C = Narrow.H i) :
    R = Narrow.A i ∧ C = Narrow.V i := by
  constructor
  · apply by_layers
    intro b k
    have rule := row_rule r k
    rw [rows] at rule
    have mask : k ∈ layer (Narrow.A i) b ↔
        (if b then k = 0 ∨ k ∈ Narrow.M i else ¬(k = 1 ∨ k ∈ Narrow.M i)) := by
      erw [key_mem_layer]
      simp only [Narrow.A, Finset.mem_filter, Finset.mem_univ, true_and,
        (digit b k).1, (digit b k).2, Finset.mem_insert]
    rw [mask]
    cases b
    · exact rule.2
    · exact rule.1
  · apply by_layers
    intro b k
    have mask : k ∈ layer (Narrow.V i) b ↔
        (if b then k ∈ ({0,1} : Finset K11) else k ∉ Narrow.H i) := by
      erw [key_mem_layer]
      simp only [Narrow.V, Finset.mem_filter, Finset.mem_univ, true_and,
        (digit b k).1, (digit b k).2]
    rw [mask, ← cols]
    cases b
    · change k ∈ layer C false ↔ k ∉ (layer C false)ᶜ
      erw [Finset.mem_compl, not_not]
      exact Iff.rfl
    · change k ∈ layer C true ↔ k ∈ ({0,1} : Finset K11)
      rw [c.1]
      exact Iff.rfl

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.LiveTwo
end
