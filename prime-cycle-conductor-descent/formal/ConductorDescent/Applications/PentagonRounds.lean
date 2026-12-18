module

public import ConductorDescent.Applications.PentagonAdvance

/-!
# Three successive reports suffice

The translations used to put the two-column arrays in their
chosen orientations also act on the four- and eight-column
arrays. Apply the same observation once more at four columns.
An empty third report is impossible for a surviving pair.
-/

public section

namespace ConductorDescent.Pentagon.Grid

/-- A round takes the previous report to the new one. -/
@[expose]
def Round (q k : ℕ) [NeZero q] [NeZero k] (turn : Prop) (past now : ℕ)
    (before after : List ℕ) : Prop :=
  ∀ F G : Frame q (2*k), Matches turn F G → Partners past before (parent F) (parent G) →
    ∃ a b, Step a ∧ Step b ∧ Partners now after (roll a F) (roll b G)

theorem Stage.Verified.round {s : Stage} [NeZero s.q] [NeZero s.k] {out : List ℕ}
    {turn : Prop} (h : s.Verified out) (ht : s.turn = true → turn) :
    Round s.q s.k turn s.past s.keyBits s.parents out :=
  fun _ _ hg hp => h.advance ht hg hp

theorem rounds_exclude {q : ℕ} [NeZero q] {turn : Prop} {extra : Stock q → Stock q → Prop}
    {roots parity quarters : List ℕ} {n₁ n₂ n₃ : ℕ}
    (h₀ : ∀ F G, First turn extra F G →
      Partners 0 roots (parent (m := 1) F) (parent (m := 1) G))
    (h₁ : Round q 1 turn 0 n₁ roots parity)
    (h₂ : Round q 2 turn n₁ n₂ parity quarters)
    (h₃ : Round q 4 turn n₂ n₃ quarters []) : Exclusion turn extra := by
  intro F G hg
  have hp := hg.second.first
  obtain ⟨a, b, ha, hb, hf⟩ := h₁ _ _ hp.matched (h₀ _ _ hp)
  have hs := hg.roll ha hb
  have hc : Partners n₁ parity (parent (m := 2) (parent (roll a F)))
      (parent (m := 2) (parent (roll b G))) := by
    rw [parent_roll (by decide) ha, parent_roll (by decide) hb,
      parent_roll (by decide) ha, parent_roll (by decide) hb]
    exact hf
  obtain ⟨c, d, he, hd, hq⟩ := h₂ _ _ hs.second.matched hc
  have ht := hs.roll he hd
  have hu : Partners n₂ quarters (parent (m := 4) (roll c (roll a F)))
      (parent (m := 4) (roll d (roll b G))) := by
    rw [parent_roll (by decide) he, parent_roll (by decide) hd]
    exact hq
  obtain ⟨_, _, _, _, _, hx, _⟩ := h₃ _ _ ht.matched hu
  exact List.not_mem_nil hx

end ConductorDescent.Pentagon.Grid
