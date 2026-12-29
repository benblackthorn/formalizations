module

public import Cyc22EraseLiveOne
public import Cyc22EraseWallGuard

public section

noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.LiveTwo
open scoped BigOperators Classical

attribute [local irreducible] rankTen

variable {q : ℂ} {A V : Finset G}

theorem live (n : LiveBridge.Narrow q A V) : Live q A V := by
  have ten := n.1
  simp only [rankTen,Finset.mem_filter,Finset.mem_univ,true_and] at ten
  obtain ⟨ca, cv, _, rk⟩ := ten
  exact ⟨ca, cv, rk, lines_of_moves ca cv rk n.2.1⟩

theorem sector (n : LiveBridge.Narrow q A V) :
    sectorKey (A,V) =
      (Split.width V, Split.width A, (Split.paired V).card, (Split.paired A).card) := by
  have cmp : ¬ minoritySize A < minoritySize V := by
    rw [minority_width, minority_width]
    exact not_lt.mpr (le_of_lt n.2.2.2.2)
  dsimp only [sectorKey]
  rw [ite_eq_right cmp, minority_width, minority_width]
theorem three_to_five {n : ℕ} (lo : 3 ≤ n) (hi : n ≤ 5) :
    n = 3 ∨ n = 4 ∨ n = 5 := by
  have read : ∀ j : Fin 6, 3 ≤ j.val → j.val = 3 ∨ j.val = 4 ∨ j.val = 5 := by decide
  exact read ⟨n, Nat.lt_succ_of_le hi⟩ lo

theorem labels (hq : IsPrimitiveRoot q 22) (n : LiveBridge.Narrow q A V)
    (short : Split.width V = 2) :
    (Split.width A = 3 ∨ Split.width A = 4 ∨ Split.width A = 5) ∧
    (Split.paired V).card = 2 ∧
    (((Split.paired A).card = 0 ∧ (A,V) ∈ motionCell q (2,Split.width A,2,0)) ∨
     ((Split.paired A).card = 1 ∧ (A,V) ∈ motionCell q (2,Split.width A,2,1))) := by
  have key := sector n
  rw [short] at key
  have paid := sharp_cover hq (A,V) n.1
  rw [key, sharp_iff] at paid
  obtain ⟨⟨_, lo, hi, cap, small, _⟩, large⟩ := paid
  have two : (Split.paired V).card = 2 := by
    refine le_antisymm cap (le_of_not_gt ?_)
    intro less
    exact (not_lt.mpr large) (max_lt less small)
  rw [two] at key
  refine ⟨three_to_five lo hi, two, ?_⟩
  have low : (Split.paired A).card = 0 ∨ (Split.paired A).card = 1 := by
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ small) with h|h
    · exact Or.inl (Nat.lt_one_iff.mp h)
    exact Or.inr h
  rcases low with h | h
  · rw [h] at key
    exact Or.inl ⟨h, (motion_read hq _).mpr ⟨⟨n.1, n.2.1⟩, key⟩⟩
  · rw [h] at key
    exact Or.inr ⟨h, (motion_read hq _).mpr ⟨⟨n.1, n.2.1⟩, key⟩⟩

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.LiveTwo
end
