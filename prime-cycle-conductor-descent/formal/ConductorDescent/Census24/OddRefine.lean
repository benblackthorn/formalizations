module

public import ConductorDescent.Census24.OddRecords

/-!
# Finishing the surviving parity comparisons

A pair represented by the two-column list has a displayed
four-column refinement. If necessary the same test is applied
at eight columns, keeping the translations chosen at four.
-/

public section

namespace ConductorDescent.Census24.OddLabels

open Pentagon Finset

namespace Parity

open Grid

variable {q a b c : ℕ} [NeZero q] {xs ys : List ℕ}

theorem exhausted (hq : q.Coprime 5) (hc : BaseBound)
    (h₄ : Round q 2 True a b xs ys) (h₈ : Round q 4 True b c ys []) :
    Exhausted q a xs := by
  intro u v hu hv hp h
  have hm (m : ℕ) [NeZero m] (hd : m ∣ 24) :=
    hp.matches (turn := True) hd fun _ => hc.turns hq hd hu hv hp
  rw [← parent_columns (m := 2) (by decide), ← parent_columns (m := 2) (by decide) v] at h
  obtain ⟨i, j, hi, hj, ht⟩ := h₄ _ _ (hm 4 (by decide)) h
  have he : Partners b ys (parent (m := 4) (roll i (columns 8 u)))
      (parent (m := 4) (roll j (columns 8 v))) := by
    rw [parent_roll (by decide) hi, parent_roll (by decide) hj,
      parent_columns (by decide), parent_columns (by decide)]
    exact ht
  obtain ⟨_, _, _, _, _, hx, _⟩ := h₈ _ _ ((hm 8 (by decide)).roll i j) he
  exact List.not_mem_nil hx

theorem empty_round : Round q 4 True b 0 [] [] := by
  rintro _ _ _ ⟨_, h, _⟩
  exact (List.not_mem_nil h).elim

end Parity

end ConductorDescent.Census24.OddLabels
