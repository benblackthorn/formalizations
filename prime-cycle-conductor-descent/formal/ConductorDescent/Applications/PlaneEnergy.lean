module

public import ConductorDescent.Applications.PlaneMarks
import ConductorDescent.Applications.PlaneRead

/-!
# Comparing the scalar energy to the row weight

The identity position has exactly one slot and four sites.
Every other occupied position has five times its number of slots.
An unoccupied position is excluded from the row sum.
-/

public section

namespace ConductorDescent.Plane

open SharpData

private theorem charge_eq {i n : ℕ} (hs : 0 < n) (hz : i = 0 → n = 1)
    (a : ℕ) (ha : a < 5) :
    (charge i n a : ℤ) = blockWeight (5 * n - if i = 0 then 1 else 0) a := by
  have he : (a : ℤ) % 5 = a := by omega
  have hn : n ≠ 0 := by omega
  have h₀ : (a : ℤ) = 0 ↔ a = 0 := by omega
  have h₁ : (a : ℤ) = 1 ↔ a = 1 := by omega
  have h₄ : (a : ℤ) = 4 ↔ a = 4 := by omega
  simp only [charge, blockWeight, he, h₀, h₁, h₄, ite_eq_right hn]
  split_ifs <;> omega

variable {u v : Fin 5 → Fin 25} {x : ℕ → ℕ} {t s r i : ℕ} {f g : Fin 25 → Fin 5}

private theorem charge_at (h : Assignment u v x t f g s) (hr : r < 2) (hi : i < 9) :
    (charge i (number t r i) (readAll t s r i) : ℤ) =
      if point x i ∈ support (row u v r) then
        blockWeight (mass (row u v r) (point x i)) (row f g r (point x i)).val
      else 0 := by
  simp only [← h.hit hr hi]
  split
  · next hn =>
      have he : point x i = 0 ↔ i = 0 :=
        ⟨fun hq => h.inj hi (by decide) (hq.trans h.mark.symm), fun hq => hq ▸ h.mark⟩
      have hm : i = 0 → number t r i = 1 := fun hq => by rw [hq]; rfl
      rw [h.read hr hi, charge_eq hn hm _ (ZMod.val_lt _), h.counts _ hr _ hi, mass]
      simp only [he]
      rfl
  next hn =>
    rw [charge, ite_eq_left (Nat.eq_zero_of_not_pos hn), Nat.cast_zero]

theorem Assignment.score (h : Assignment u v x t f g s) (hr : r < 2) :
    (score t s r : ℤ) = weight (row u v r) (row f g r) := by
  let F (d : Fin 25) := if d ∈ support (row u v r)
    then blockWeight (mass (row u v r) d) (row f g r d).val else 0
  have he : weight (row u v r) (row f g r) = ∑ d, F d := by
    unfold F
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
    rfl
  rw [he, ← h.indexed F (fun d hd => ite_eq_right (fun hm => hd (row_subset u v r hm))),
    Plane.score, addUp_eq, Nat.cast_sum]
  exact Finset.sum_congr rfl fun i hi => charge_at h hr (Finset.mem_range.mp hi)

end ConductorDescent.Plane
