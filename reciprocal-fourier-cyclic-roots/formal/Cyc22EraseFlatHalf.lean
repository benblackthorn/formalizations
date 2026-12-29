module

import Cyc22EraseLiveLabels
public import Cyc22EraseFlatSquares

public section

noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.LiveTwo.Flat
open scoped BigOperators Classical

/-- Nonzero quadratic residues in the flat case. -/
abbrev quads : Finset K11 := {1,3,4,5,9}
/-- Quadratic nonresidues in the flat case. -/
abbrev nonquads : Finset K11 := {2,6,7,8,10}

private def box (a b c d e f g h i j k : Bool) : Finset K11 :=
  Finset.univ.filter (fun x : K11 =>
    (match x.val with
     | 0 => a
     | 1 => b
     | 2 => c
     | 3 => d
     | 4 => e
     | 5 => f
     | 6 => g
     | 7 => h
     | 8 => i
     | 9 => j
     | _ => k) = true)

private theorem read_all (M : Finset K11) :
    ∃ a b c d e f g h i j k : Bool, M = box a b c d e f g h i j k := by
  refine ⟨decide (0 ∈ M), decide (1 ∈ M), decide (2 ∈ M), decide (3 ∈ M),
    decide (4 ∈ M), decide (5 ∈ M), decide (6 ∈ M), decide (7 ∈ M),
    decide (8 ∈ M), decide (9 ∈ M), decide (10 ∈ M), ?_⟩
  have digits : ∀ x : K11, x=0 ∨ x=1 ∨ x=2 ∨ x=3 ∨ x=4 ∨ x=5 ∨
      x=6 ∨ x=7 ∨ x=8 ∨ x=9 ∨ x=10 := by decide
  have read (y : K11) : y ∈ M ↔ y ∈ (Finset.univ : Finset K11) ∧ decide (y ∈ M) = true := by
    simp
  ext x
  rw [box, Finset.mem_filter]
  rcases digits x with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact read 0
  · exact read 1
  · exact read 2
  · exact read 3
  · exact read 4
  · exact read 5
  · exact read 6
  · exact read 7
  · exact read 8
  · exact read 9
  · exact read 10

private abbrev Screen (M : Finset K11) : Prop :=
  ((M.card = 3 → (∑ x ∈ M, x) = 0 → square M = 0 → False) ∧
   (M.card = 4 → (∑ x ∈ M, x) = 0 → square M = 0 → False) ∧
   (M.card = 5 → (∑ x ∈ M, x) = 0 → square M = 0 → M = quads ∨ M = nonquads))

private theorem block0 : ∀ d e f g h i j k : Bool,
    Screen (box false false false d e f g h i j k) := by
  intro d e f
  cases d <;> cases e <;> cases f <;> decide

private theorem block1 : ∀ d e f g h i j k : Bool,
    Screen (box false false true d e f g h i j k) := by
  intro d e f
  cases d <;> cases e <;> cases f <;> decide

private theorem block2 : ∀ d e f g h i j k : Bool,
    Screen (box false true false d e f g h i j k) := by
  intro d e f
  cases d <;> cases e <;> cases f <;> decide

private theorem block3 : ∀ d e f g h i j k : Bool,
    Screen (box false true true d e f g h i j k) := by
  intro d e f
  cases d <;> cases e <;> cases f <;> decide

private theorem block4 : ∀ d e f g h i j k : Bool,
    Screen (box true false false d e f g h i j k) := by
  intro d e f
  cases d <;> cases e <;> cases f <;> decide

private theorem block5 : ∀ d e f g h i j k : Bool,
    Screen (box true false true d e f g h i j k) := by
  intro d e f
  cases d <;> cases e <;> cases f <;> decide

private theorem block6 : ∀ d e f g h i j k : Bool,
    Screen (box true true false d e f g h i j k) := by
  intro d e f
  cases d <;> cases e <;> cases f <;> decide

private theorem block7 : ∀ d e f g h i j k : Bool,
    Screen (box true true true d e f g h i j k) := by
  intro d e f
  cases d <;> cases e <;> cases f <;> decide

private theorem all_cards (M : Finset K11) : Screen M := by
  obtain ⟨a,b,c,d,e,f,g,h,i,j,k,rfl⟩ := read_all M
  cases a <;> cases b <;> cases c
  · exact block0 d e f g h i j k
  · exact block1 d e f g h i j k
  · exact block2 d e f g h i j k
  · exact block3 d e f g h i j k
  · exact block4 d e f g h i j k
  · exact block5 d e f g h i j k
  · exact block6 d e f g h i j k
  · exact block7 d e f g h i j k

theorem halves {M : Finset K11} (lo : 3 ≤ M.card) (hi : M.card ≤ 5)
    (mean : (∑ x ∈ M, x) = 0) (sq : square M = 0) : M = quads ∨ M = nonquads := by
  obtain ⟨three,four,five⟩ := all_cards M
  have cards : M.card = 3 ∨ M.card = 4 ∨ M.card = 5 := three_to_five lo hi
  rcases cards with h|h|h
  · exact (three h mean sq).elim
  · exact (four h mean sq).elim
  · exact five h mean sq

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.LiveTwo.Flat
end
