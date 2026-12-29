module

public import Cyc22EraseLiveEast
public import Cyc22EraseLiveRollEdge

public section

noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.LiveFour.Deck
open scoped BigOperators Classical
open Split (layer)
open Split.Dyad (chi)

/-- First four-key row in the finite determinant check. -/
abbrev A := row 0
/-- Reflection of the fourth four-key row. -/
abbrev EStar := mirror (row 3)

theorem flipped : EStar = ({4,5,7,10} : Finset Key) := by decide

theorem at_A :
    minor (bill (residue 1) A (face 0) (face 1)) (face 0) (face 1).b (face 1).c =
      (5 : Small) := by decide

theorem at_EStar :
    minor (bill (residue 1) EStar (face 0) (face 1)) (face 0) (face 1).b (face 1).c =
      (4 : Small) := by decide

theorem A_edge : ∀ t, rollEdge A (face 0) (face 1) t = 0 := by decide

theorem EStar_edge : ∀ t, rollEdge EStar (face 0) (face 1) t = 0 := by
  rw [flipped]
  decide

variable {q : ℂ} {M : Finset Key} {V : Finset G}

theorem reject (hq : IsPrimitiveRoot q 22)
    (whereAt : M = A ∨ M = EStar)
    (live : Live q (rows M) V) (labels : Fields V (face 0) (face 1)) : False := by
  have keys : 0 ∉ M ∧ 1 ∉ M ∧ 2 ∉ M := by
    rcases whereAt with rfl|rfl <;> decide
  have nz : minor (bill (chi q) M (face 0) (face 1)) (face 0) (face 1).b (face 1).c ≠ 0 := by
    refine nonzero (M := M) (I := face 0) (H := face 1) hq ⟨1,by decide,?_⟩
    rcases whereAt with rfl|rfl
    · rw [at_A]
      decide
    · rw [at_EStar]
      decide
  have rise_ne := east_live hq keys.1 keys.2.1 keys.2.2 live labels (faces 0) nz
  apply rise_ne
  apply zero_edge hq
  rcases whereAt with rfl|rfl
  · exact A_edge
  · exact EStar_edge

theorem reject_flipped (hq : IsPrimitiveRoot q 22)
    (live : Live q (rows (row 3)) V) (labels : Fields V (face 1) (face 0)) : False := by
  have sz : (layer V true).card = 4 := by
    rw [labels.1]
    exact (face 1).four (faces 1)
  obtain ⟨other,_,_⟩ := swap hq live sz
  refine reject (M := EStar) hq (Or.inr rfl) other ⟨?_,?_⟩
  · rw [switch_cols]
    exact labels.2
  · rw [bit_compl,switch_cols,bit_compl,compl_compl]
    exact labels.1

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.LiveFour.Deck
end
