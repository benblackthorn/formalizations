module

public import Cyc22EraseLiveMoment

public section

noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.LiveTwo
open scoped BigOperators

/-- Explicit list of permitted second-wall strips. -/
abbrev Strip (M : Finset K11) : Prop :=
  M = {2,5} ∨ M = {2,7} ∨ M = {10,5} ∨
  M = {10,7} ∨ M = {4,8,5} ∨ M = {4,8,7} ∨
  M = {2,4,6} ∨ M = {2,8,6} ∨ M = {10,4,6} ∨
  M = {10,8,6} ∨ M = {2,10,5,7} ∨ M = {2,10,3,4} ∨
  M = {2,10,3,8} ∨ M = {2,10,9,4} ∨ M = {2,10,9,8} ∨
  M = {3,9,2,6} ∨ M = {3,9,10,6} ∨ M = {3,9,4,5} ∨
  M = {3,9,4,7} ∨ M = {3,9,8,5} ∨ M = {3,9,8,7}

private def tuck (x : K11) (b : Bool) (S : Finset K11) :=
  if b then insert x S else S

private theorem at_tuck (x k : K11) (M S : Finset K11) :
    x ∈ tuck k (decide (k ∈ M)) S ↔ (x = k ∧ k ∈ M) ∨ x ∈ S := by
  by_cases e : k ∈ M <;> simp [tuck,e]

private def build (a b c d e f g h i : Bool) : Finset K11 :=
  tuck 2 a (tuck 3 b (tuck 4 c (tuck 5 d (tuck 6 e
    (tuck 7 f (tuck 8 g (tuck 9 h (tuck 10 i ∅))))))))

theorem digits : ∀ x : K11, x ≠ 0 → x ≠ 1 →
    x=2 ∨ x=3 ∨ x=4 ∨ x=5 ∨ x=6 ∨ x=7 ∨ x=8 ∨ x=9 ∨ x=10 := by decide

private theorem restore (M : Finset K11) (z : 0 ∉ M) (o : 1 ∉ M) :
    ∃ a b c d e f g h i : Bool, M = build a b c d e f g h i := by
  refine ⟨decide (2 ∈ M), decide (3 ∈ M), decide (4 ∈ M), decide (5 ∈ M),
    decide (6 ∈ M), decide (7 ∈ M), decide (8 ∈ M), decide (9 ∈ M), decide (10 ∈ M), ?_⟩
  ext x
  simp only [build, at_tuck]
  constructor
  · intro hx
    have nz : x ≠ 0 := fun eq => z (eq ▸ hx)
    have no : x ≠ 1 := fun eq => o (eq ▸ hx)
    rcases digits x nz no with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [hx]
  · rintro (⟨rfl,t⟩ | ⟨rfl,t⟩ | ⟨rfl,t⟩ | ⟨rfl,t⟩ | ⟨rfl,t⟩ |
      ⟨rfl,t⟩ | ⟨rfl,t⟩ | ⟨rfl,t⟩ | ⟨rfl,t⟩ | empty)
    all_goals first | exact t | simp at empty

/-- Decision procedure for the second-wall strip list. -/
local instance (M : Finset K11) : Decidable (Strip M) := by
  unfold Strip
  infer_instance

private theorem split_cube : ∀ a b c d e f g h i : Bool,
    let M := build a b c d e f g h i
    2 ≤ M.card → M.card ≤ 4 → moment M = 0 → Strip M := by
  intro a b c d
  cases a <;> cases b <;> cases c <;> cases d <;> decide +kernel

theorem candidates {M : Finset K11} {l m : K11} (keys : Keys M l m)
    (test : Tickets M l m) : Strip M := by
  obtain ⟨lo,hi,off,miss,ne,_⟩ := keys
  obtain ⟨a,b,c,d,e,f,g,h,i,rfl⟩ := restore M off miss
  exact split_cube a b c d e f g h i lo hi (moment_zero ne test)

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.LiveTwo
end
