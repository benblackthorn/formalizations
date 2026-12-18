module

public import ConductorDescent.Applications.PlaneClashes
import ConductorDescent.Applications.PlaneRepeated
import ConductorDescent.Applications.PlaneScan

/-!
# From failure of all lifts to a surviving allocation

Use a pair of within-row edges witnessing the failure for each
of the twelve tested multipliers. The allocation passes the
repeated-incidence test as well.
-/

public section

namespace ConductorDescent.Plane

open SharpData

variable {u v : Fin 5 → Fin 25} {x : ℕ → ℕ} {t : ℕ}

private theorem index (h : Allocation u v x t) {a b : ℕ}
    (hw : Within ((support u).image Fin.val) ((support v).image Fin.val) a b) :
    ∃ i < 9, ∃ j < 9, x i = a ∧ x j = b ∧ (together i j).testBit t = true := by
  have hs (w : Fin 5 → Fin 25) (hsub : support w ⊆ support u ∪ support v)
      (a : ℕ) (ha : a ∈ (support w).image Fin.val) :
      ∃ i < 9, x i = a ∧ point x i ∈ support w := by
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨i, hi, rfl⟩ := h.covers _ (hsub hd)
    exact ⟨i, hi, (h.val hi).symm, hd⟩
  rcases hw with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · obtain ⟨i, hi, h₁, h₂⟩ := hs u Finset.subset_union_left _ ha
    obtain ⟨j, hj, h₃, h₄⟩ := hs u Finset.subset_union_left _ hb
    exact ⟨i, hi, j, hj, h₁, h₃, (h.together hi hj).mpr (Or.inl ⟨h₂, h₄⟩)⟩
  obtain ⟨i, hi, h₁, h₂⟩ := hs v Finset.subset_union_right _ ha
  obtain ⟨j, hj, h₃, h₄⟩ := hs v Finset.subset_union_right _ hb
  exact ⟨i, hi, j, hj, h₁, h₃, (h.together hi hj).mpr (Or.inr ⟨h₂, h₄⟩)⟩

private theorem failed (h : Allocation u v x t) (hp : Pattern u v)
    (n : ℕ) (hn : n ≤ 12) : (failures x (bins x) n).testBit t = true := by
  induction n with
  | zero => exact all_bit h.small
  | succ n ih =>
    rw [failures, Nat.testBit_and, ih (by omega), Bool.true_and]
    by_contra hf
    apply hp.2.2.2.2.2
    refine ⟨n + 1, by omega, by omega, fun a b c d h₁ h₂ hc => ?_⟩
    obtain ⟨i, hi, j, hj, rfl, rfl, hm⟩ := index h h₁
    obtain ⟨k, hk, l, hl, rfl, rfl, hn⟩ := index h h₂
    by_contra hne
    exact hf (flag_clash h hi hj hk hl hm hn hc hne)

theorem candidate (h : Allocation u v x t) (hp : Pattern u v) :
    (candidates x).testBit t = true := by
  refine (omit_iff h.small).mpr ⟨failed h hp 12 le_rfl, ?_⟩
  intro hq
  obtain ⟨E, he, h₁⟩ := union_iff.mp hq
  obtain ⟨d, hd, rfl⟩ := List.mem_map.mp he
  have hd' := List.mem_range.mp hd
  exact h.not_lonely hp (d := ⟨d + 1, by omega⟩)
    (fun he => Nat.succ_ne_zero d (congrArg Fin.val he)) h₁

theorem sign_test (h : Allocation u v x t) (hp : Pattern u v)
    (hc : scan (fun t => !valid t || checkSigns x t) 0 (candidates x) 14 = true) :
    checkSigns x t = true := by
  have hs := scan_index hc h.small (candidate h hp)
  simpa only [h.valid hp, Bool.not_true, Bool.false_or] using hs

end ConductorDescent.Plane
