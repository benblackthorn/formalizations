module

public import ConductorDescent.Applications.LeastPrimitive
public import ConductorDescent.Applications.RefinementContract
import ConductorDescent.Applications.MotionPermute

/-!
# A recoding with a new zero is constant

A map on the heights preserving all within-row differences
preserves the pentagon partitions. If it sends one additional
moving site to zero, minimality makes the whole image zero.
-/

public section

namespace ConductorDescent.MinimalMotion

open Motion

variable {A B : CyclicTime 29 → ℂ} {U V X Y : Heights} {r : ℕ} {g : ℤ → ℤ}

theorem finite_bound (X : Heights) :
    ∃ s : ℕ, ∀ i, |X i| ≤ (s : ℤ) := by
  refine ⟨Finset.univ.sup (fun i => (X i).natAbs), fun i => ?_⟩
  rw [← Int.natCast_natAbs]
  exact Int.ofNat_le.mpr (Finset.le_sup (f := fun j => (X j).natAbs) (Finset.mem_univ i))

theorem Least.stationary (h : Least U V r) (hf : Frame A B X Y 5)
    (hm : mass X Y < mass U V) : (∀ i, X i = 0) ∧ (∀ i, Y i = 0) := by
  by_contra! hn
  have hp : 0 < mass X Y := by
    rw [positive]
    by_cases hs : ∀ i, X i = 0
    · exact .inr (hn hs)
    push Not at hs
    exact .inl hs
  obtain ⟨s, hx⟩ := finite_bound X
  obtain ⟨t, hy⟩ := finite_bound Y
  have hl : Limited X Y (s + t) := by
    exact ⟨fun i => (hx i).trans (by omega), fun i => (hy i).trans (by omega)⟩
  exact hm.not_ge (h.fewest _ _ hp ⟨_, _, _, _, hf, hl, rfl⟩)

private theorem drop (h : Least U V r) (hf : Frame A B U V 5) (hg : g 0 = 0)
    (hu : Compatible g U) (hv : Compatible g V) {i : CyclicTime 29}
    (hi : U i ≠ 0) (he : g (U i) = 0) :
    (∀ j, g (U j) = 0) ∧ (∀ j, g (V j) = 0) := by
  have hs (X : Heights) : support (g ∘ X) ⊆ support X := by
    apply support_le
    intro j hj
    rw [Function.comp_apply, hj, hg]
  have ht : support (g ∘ U) ⊂ support U := by
    apply (Finset.ssubset_iff_of_subset (hs U)).mpr
    exact ⟨i, mem_support.mpr hi, fun hn => mem_support.mp hn he⟩
  exact h.stationary (Refinement.change_heights hf hg hu hv)
    (Nat.add_lt_add_of_lt_of_le (Finset.card_lt_card ht) (Finset.card_le_card (hs V)))

theorem linear (hu : Compatible g U) (a b : ℤ) :
    Compatible (fun x => a * g x - b * x) U := by
  intro i j
  dsimp only
  rw [hu i j, mul_sub, mul_sub, sub_sub_sub_comm]

private theorem at_site (h : Least U V r) (hf : Frame A B U V 5) (hg : g 0 = 0)
    (hu : Compatible g U) (hv : Compatible g V) {i : CyclicTime 29} (hi : U i ≠ 0) :
    (∀ j, U i * g (U j) = g (U i) * U j) ∧
      (∀ j, U i * g (V j) = g (U i) * V j) := by
  have hz : U i * g 0 - g (U i) * 0 = 0 := by simp [hg]
  obtain ⟨hx, hy⟩ := drop h hf hz (linear hu _ _) (linear hv _ _) hi (sub_eq_zero.mpr
    (mul_comm _ _))
  exact ⟨fun j => sub_eq_zero.mp (hx j), fun j => sub_eq_zero.mp (hy j)⟩

theorem Least.proportional (h : Least U V r) (hf : Frame A B U V 5) (hg : g 0 = 0)
    (hu : Compatible g U) (hv : Compatible g V) :
    ∃ a b : ℤ, a ≠ 0 ∧ (∀ j, a * g (U j) = b * U j) ∧
      (∀ j, a * g (V j) = b * V j) := by
  rcases positive.mp h.moving with ⟨i, hi⟩ | ⟨i, hi⟩
  · exact ⟨U i, g (U i), hi, at_site h hf hg hu hv hi⟩
  exact ⟨V i, g (V i), hi, (at_site h.swap hf.swap hg hv hu hi).symm⟩

end ConductorDescent.MinimalMotion
