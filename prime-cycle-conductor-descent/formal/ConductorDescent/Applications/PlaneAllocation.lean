module

public import ConductorDescent.Applications.PlaneLabels
public import ConductorDescent.Applications.PlaneSearch
import ConductorDescent.Applications.PlaneScan

/-!
# Encoding the two rows

On each signed class the counts in the two rows and the two
orientations sum to two. A decimal digit lists precisely these
four multiplicities. Pack four such choices in the same order as
the positive representatives of the occupied signed classes.
-/

public section

namespace ConductorDescent.Plane

open SharpData

/-- Read row zero or one of a pair. -/
@[expose]
def row {α : Type*} (u v : α) (r : ℕ) : α := if r = 0 then u else v

/-- All occupied digits, with their exact slot multiplicities. -/
structure Allocation (u v : Fin 5 → Fin 25) (x : ℕ → ℕ) (t : ℕ) : Prop extends Labels u v x where
  small : t < 10000
  counts : ∀ r < 2, ∀ i < 9, number t r i = count (row u v r) (point x i)

private theorem tabulate {a b c d : ℕ} (he : a + b + (c + d) = 2) :
    ∃ k < 10, multiplicity k 0 = a ∧ multiplicity k 1 = c ∧
      multiplicity k 2 = b ∧ multiplicity k 3 = d := by
  have table : ∀ a b c d : Fin 3, a.val + b.val + (c.val + d.val) = 2 →
      ∃ k : Fin 10, multiplicity k.val 0 = a.val ∧ multiplicity k.val 1 = c.val ∧
        multiplicity k.val 2 = b.val ∧ multiplicity k.val 3 = d.val := by decide
  obtain ⟨k, hk⟩ := table ⟨a, by omega⟩ ⟨b, by omega⟩ ⟨c, by omega⟩ ⟨d, by omega⟩ he
  exact ⟨k.val, k.isLt, hk⟩

variable {u v : Fin 5 → Fin 25} {x : ℕ → ℕ} {t : ℕ}

theorem column_bound {i : ℕ} : column i < 4 := Nat.mod_lt _ (by decide)

theorem allocation (hp : Pattern u v) (h : Labels u v x) : ∃ t, Allocation u v x t := by
  have ht (j : ℕ) : ∃ k < 10, j < 4 →
      multiplicity k 0 = count u (point x (1 + j)) ∧
      multiplicity k 1 = count u (point x (5 + j)) ∧
      multiplicity k 2 = count v (point x (1 + j)) ∧
      multiplicity k 3 = count v (point x (5 + j)) := by
    by_cases hj : j < 4
    · have he := class_count hp (h.positive _ hj)
      rw [signedCount, ← h.opposite _ hj] at he
      obtain ⟨k, hk, hq⟩ := tabulate he
      exact ⟨k, hk, fun _ => hq⟩
    exact ⟨0, by decide, fun he => (hj he).elim⟩
  choose f hf he using ht
  obtain ⟨ha, hd⟩ := packing (f := f) (fun i _ => hf i)
  refine ⟨_, h, ha, fun r hr i hi => ?_⟩
  by_cases hz : i = 0
  · subst i
    rw [h.mark]
    rcases (show r = 0 ∨ r = 1 by omega) with rfl | rfl
    · exact hp.1.symm
    exact hp.2.1.symm
  rw [number, ite_eq_right hz, hd _ column_bound]
  obtain ⟨h₀, h₁, h₂, h₃⟩ := he (column i) column_bound
  have hj : (i ≤ 4 → 1 + column i = i) ∧ (4 < i → 5 + column i = i) := by
    unfold column
    omega
  unfold place row
  rcases (show r = 0 ∨ r = 1 by omega) with rfl | rfl <;> by_cases hm : i ≤ 4
  · rw [ite_eq_left hm]
    rwa [hj.1 hm] at h₀
  · rw [ite_eq_right hm]
    rwa [hj.2 (by omega)] at h₁
  · rw [ite_eq_left hm]
    rwa [hj.1 hm] at h₂
  rw [ite_eq_right hm]
  rwa [hj.2 (by omega)] at h₃

theorem addUp_eq (f : ℕ → ℕ) (n : ℕ) : addUp f n = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp [addUp]
  | succ n ih => rw [addUp, Finset.sum_range_succ, ih]

theorem Labels.indexed (h : Labels u v x) {α : Type*} [AddCommMonoid α]
    (f : Fin 25 → α) (hf : ∀ d, d ∉ support u ∪ support v → f d = 0) :
    (∑ i ∈ Finset.range 9, f (point x i)) = ∑ d, f d := by
  have hi : Set.InjOn (point x) ↑(Finset.range 9) :=
    fun _ h₁ _ h₂ => h.inj (Finset.mem_range.mp h₁) (Finset.mem_range.mp h₂)
  rw [← Finset.sum_image hi]
  refine Finset.sum_subset (Finset.subset_univ _) (fun d _ hd => hf d fun he => ?_)
  obtain ⟨i, hi, he⟩ := h.covers _ he
  exact hd (Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr hi, he⟩)

theorem Allocation.valid (h : Allocation u v x t) (hp : Pattern u v) : valid t = true := by
  have hc (r : ℕ) (hr : r < 2) : addUp (number t r) 9 = 5 := by
    rw [addUp_eq, Finset.sum_congr rfl (fun i hi => h.counts r hr i (Finset.mem_range.mp hi)),
      h.indexed (count (row u v r)) ?_, counts_total]
    intro d hd
    rw [Finset.mem_union, ← count_pos, ← count_pos] at hd
    unfold row
    split <;> omega
  have ho := hp.2.2.1
  rw [Finset.mem_union, ← count_pos, ← count_pos] at ho
  rw [Plane.valid, h.counts _ (by decide) _ (by decide), h.counts _ (by decide) _ (by decide),
    h.generator, hc _ (by decide), hc _ (by decide)]
  simp only [row, ite_true, ite_false, Nat.succ_ne_zero, bne_iff_ne, beq_self_eq_true,
    Bool.and_true]
  omega

end ConductorDescent.Plane
