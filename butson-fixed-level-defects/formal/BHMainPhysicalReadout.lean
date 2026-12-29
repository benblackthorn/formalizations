module

public import BHMainPhysicalLimits
import BHMainPhysicalSeries

public section

noncomputable section

namespace BHMain.Physical
open BHT11Levels (exceptional)
open scoped Classical

theorem ordinary_nonempty {k : ℕ} (hk : 0 < k) : (ordinary k).Nonempty := by
  obtain ⟨M,h,d⟩ := full_domain hk
  exact ⟨Q M / E M, M, h, d, rfl⟩

theorem marked_nonempty {k : ℕ} (hk : 1 < k) : (marked k).Nonempty := by
  obtain ⟨F,h,d⟩ := marked_domain hk
  exact ⟨Q' F / E' F, F, h, d, rfl⟩

theorem readout (k : ℕ) (hk : 0 < k) :
    (ordinary k).Nonempty ∧
    sInf (ordinary k) = (if exceptional k then 1 else 0) ∧
    (1 < k → (marked k).Nonempty ∧
      sInf (marked k) = (if exceptional k then 1 else 0)) ∧
    (k = 1 → marked k = ∅) ∧
    (¬ exceptional k → Simultaneous k ∧ sInf (straight k) = 0) := by
  refine ⟨ordinary_nonempty hk, ?_, ?_, ?_, ?_⟩
  · by_cases small : exceptional k
    · rw [ite_eq_left small]
      exact ordinary_one hk small
    · rw [ite_eq_right small]
      let : NeZero k := ⟨hk.ne'⟩
      exact (all_zero (outside hk small)).1
  · intro big
    refine ⟨marked_nonempty big, ?_⟩
    by_cases small : exceptional k
    · rw [ite_eq_left small]
      exact marked_one big small
    · rw [ite_eq_right small]
      let : NeZero k := ⟨hk.ne'⟩
      exact (all_zero (outside hk small)).2.1
  · intro one
    subst k
    exact no_mark_one
  · intro large
    let : NeZero k := ⟨hk.ne'⟩
    have h := outside hk large
    exact ⟨h,(all_zero h).2.2⟩

end BHMain.Physical
