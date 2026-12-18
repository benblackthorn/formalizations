module

public import ConductorDescent.Applications.CoverReject

/-!
# All choices from the complementary set

If there is room for only one extra site, a proposed smaller
set occurs after deleting one of the recorded positions.
-/

public section

namespace ConductorDescent.ThinProducts

open DifferenceTests

open Finset

variable {R n : ℕ} {S T : Finset (ZMod 29)} {z x y : ZMod 29}

theorem missed (h : Mask R S) (hs : (firstRow z x y).card = 5)
    (ht : T ⊆ S) (hn : T.card = n) (hb : n ≤ 20)
    (hl : large z.val x.val y.val n R = true) :
    ¬ Partner (firstRow z x y) T := by
  intro hp
  have ht' : T.card ≤ 20 := hn ▸ hb
  simp only [large, tally h, beq_iff_eq] at hl
  split at hl
  next he =>
    obtain rfl := eq_of_subset_of_card_le ht (he.trans hn.symm).le
    rw [← hn, acceptable h hs ht' hp] at hl
    contradiction
  rw [Bool.and_eq_true, beq_iff_eq] at hl
  obtain ⟨u, hu⟩ := card_eq_one.mp (show (S \ T).card = 1 by
    rw [card_sdiff_of_subset ht, hl.1, hn]; omega)
  obtain ⟨hu₁, hu₂⟩ := mem_sdiff.mp (show u ∈ S \ T by simp [hu])
  have he : S.erase u = T := by
    ext i
    rw [mem_erase]
    constructor
    · rintro ⟨h₁, h₂⟩
      by_contra h₃
      have hh := mem_sdiff.mpr ⟨h₂, h₃⟩
      rw [hu, mem_singleton] at hh
      exact h₁ hh
    exact fun hi => ⟨fun e => hu₂ (e ▸ hi), ht hi⟩
  have hm := h.erase hu₁
  rw [he] at hm
  have hc := below_at hl.2 u.val_lt
  rw [(h u).mpr hu₁, Bool.not_true, Bool.false_or, ← hn, acceptable hm hs ht' hp] at hc
  contradiction

end ConductorDescent.ThinProducts
