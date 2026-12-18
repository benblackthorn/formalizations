module

public import ConductorDescent.Applications.RefinementSmall

/-!
# Contracting an unsplit pair of heights

If both rows miss a residue modulo four, all the pentagons
survive a reduction in the absolute height bound. The reduction
preserves each parity mask.
-/

public section

namespace ConductorDescent.Refinement

open Motion

variable {ι : Type*} {r : ℕ} {W : ι → ℂ} {H K : ι → ℤ}
    {A B : CyclicTime 29 → ℂ} {U V : Heights} {a M : ℕ}

private theorem transform (h : Partition r W H) (g : ℤ → ℤ) (hk : ∀ i, K i = g (H i)) :
    Partition r W K := by
  obtain ⟨e, w, b, hw, hb⟩ := h
  refine ⟨e, w, g ∘ b, hw, fun i j => ⟨(hb i j).1, ?_⟩⟩
  rw [hk, (hb i j).2]
  rfl

theorem change_heights {q : ℕ} (h : Frame A B U V q) {g : ℤ → ℤ} (hg : g 0 = 0)
    (hu : Compatible g U) (hv : Compatible g V) : Frame A B (g ∘ U) (g ∘ V) q := by
  have row (X : Heights) : ∀ i, completed (g ∘ X) i = g (completed X i) := by
    rintro (_ | i)
    · exact hg.symm
    rfl
  refine ⟨h.first, h.second, ⟨transform h.rows.1 g (row U),
    transform h.rows.2 g (row V)⟩, fun t ht => transform (h.lags t ht) g ?_⟩
  rintro ((_ | i) | (_ | i))
  · exact hg.symm
  · exact (hu _ _).symm
  · exact hg.symm
  exact (hv _ _).symm

private theorem shrink (hm : 2 ≤ M) (hl : ∀ i, |U i| ≤ (M + 1 : ℕ)) :
    ∀ i, |(later 4 ∘ U) i| ≤ M := by
  intro i
  have := abs_le.mp (hl i)
  rw [Function.comp_apply, later, abs_le]
  omega

private theorem same (U : Heights) : oddSites (later 4 ∘ U) = oddSites U := by
  ext i
  rw [odd_mem, odd_mem, Int.odd_iff, Int.odd_iff, Function.comp_apply, later_parity]

private theorem small_active (hl : ∀ i, |U i| ≤ (2 : ℕ)) (ho : 0 < (oddSites U).card) :
    Active U := by
  obtain ⟨i, hi⟩ := Finset.card_pos.mp ho
  have h := Int.odd_iff.mp (odd_mem.mp hi)
  refine ⟨Multiplicative.ofAdd i, ?_⟩
  have := abs_le.mp (hl (Multiplicative.ofAdd i))
  omega

theorem concentrate (hf : Frame A B U V (5 ^ a)) (hl : Limited U V M)
    (ho : OddPair (oddSites U) (oddSites V)) :
    ∃ X Y, Frame A B X Y (5 ^ a) ∧ Limited X Y M ∧
      oddSites X = oddSites U ∧ oddSites Y = oddSites V ∧ (Full X ∨ Full Y) := by
  induction M using Nat.strong_induction_on generalizing U V with
  | ind M ih =>
    by_cases hs : Full U ∨ Full V
    · exact ⟨U, V, hf, hl, rfl, rfl, hs⟩
    have hm : 2 < M := by
      by_contra! he
      have hl' : Limited U V 2 :=
        ⟨fun i => (hl.1 i).trans (by omega), fun i => (hl.2 i).trans (by omega)⟩
      exact hs (full_of_small hf hl' (small_active hl'.1 ho.first.1))
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : M ≠ 0)
    have hc := hf.counts 0
    obtain ⟨hx, hy⟩ := sparse_codes ho hc (not_or.mp hs).1 (not_or.mp hs).2
    have hg := change_heights hf (g := later 4) (by decide)
      (hx.compatible (by decide) hc.marks.1) (hy.compatible (by decide) hc.marks.2)
    obtain ⟨X, Y, h', hl', h₁, h₂, h₃⟩ := ih m (by omega) hg
      ⟨shrink (by omega) hl.1, shrink (by omega) hl.2⟩ (by rwa [same, same])
    exact ⟨X, Y, h', ⟨fun i => (hl'.1 i).trans (by omega),
      fun i => (hl'.2 i).trans (by omega)⟩, h₁.trans (same U), h₂.trans (same V), h₃⟩

end ConductorDescent.Refinement
