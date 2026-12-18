module

public import ConductorDescent.Applications.PlaneAllocation
public import ConductorDescent.Applications.PlaneBasics

/-!
# Reading the directed edges

At the bit of the actual allocation, a position is present just
when its label occurs. The two-endpoint test expresses the
within-row condition, with no extra cross-row edges.
-/

public section

namespace ConductorDescent.Plane

open SharpData

theorem union_iff {α : Type} {f : α → ℕ} {L : List α} {t : ℕ} :
    (unionList f L).testBit t = true ↔ ∃ i ∈ L, (f i).testBit t = true := by
  induction L with
  | nil => simp [unionList]
  | cons a L ih => simp [unionList, Nat.testBit_or, ih]

variable {u v : Fin 5 → Fin 25} {x : ℕ → ℕ} {t i j r d : ℕ}

theorem present_bit (ht : t < 10000) :
    (present r i).testBit t = true ↔ 0 < number t r i := by
  rw [present, number]
  by_cases hi : i = 0
  · rw [ite_eq_left hi, ite_eq_left hi, all_bit ht]
    decide
  rw [ite_eq_right hi, ite_eq_right hi, plane_iff column_bound, and_iff_right ht]
  exact decide_eq_true_iff

theorem once_bit (ht : t < 10000) :
    (once r i).testBit t = true ↔ number t r i = 1 := by
  rw [once, number]
  by_cases hi : i = 0
  · rw [ite_eq_left hi, ite_eq_left hi, all_bit ht]
    decide
  rw [ite_eq_right hi, ite_eq_right hi, plane_iff column_bound, and_iff_right ht, beq_iff_eq]

theorem Allocation.hit (h : Allocation u v x t) (hr : r < 2) (hi : i < 9) :
    0 < number t r i ↔ point x i ∈ support (row u v r) := by
  rw [h.counts _ hr _ hi, count_pos]

theorem Allocation.together (h : Allocation u v x t) (hi : i < 9) (hj : j < 9) :
    (together i j).testBit t = true ↔ Within (support u) (support v) (point x i) (point x j) := by
  simp only [Plane.together, Nat.testBit_or, Nat.testBit_and, Bool.or_eq_true,
    Bool.and_eq_true, present_bit h.small, h.hit (r := 0) (by decide) hi,
    h.hit (r := 1) (by decide) hi, h.hit (r := 0) (by decide) hj,
    h.hit (r := 1) (by decide) hj]
  rfl

theorem Allocation.unique (h : Allocation u v x t) (hi : i < 9) (hj : j < 9) :
    (unique i j).testBit t = true ↔
      (count u (point x i) = 1 ∧ count u (point x j) = 1) ∧
        ¬ (point x i ∈ support v ∧ point x j ∈ support v) ∨
      (count v (point x i) = 1 ∧ count v (point x j) = 1) ∧
        ¬ (point x i ∈ support u ∧ point x j ∈ support u) := by
  simp only [Plane.unique, Nat.testBit_or, Bool.or_eq_true, omit_iff h.small, Nat.testBit_and,
    Bool.and_eq_true, once_bit h.small, present_bit h.small, h.counts 0 (by decide) _ hi,
    h.counts 0 (by decide) _ hj, h.counts 1 (by decide) _ hi, h.counts 1 (by decide) _ hj,
    count_pos]
  rfl

theorem edges_iff {e : ℕ × ℕ} :
    e ∈ edges x d ↔ e.1 < 9 ∧ e.2 < 9 ∧ (x e.1 + 25 - x e.2) % 25 = d := by
  rcases e with ⟨i, j⟩
  simp only [edges, List.mem_flatMap, List.mem_range, List.mem_map, List.mem_filter,
    Prod.mk.injEq, beq_iff_eq]
  aesop

theorem Labels.edge (h : Labels u v x) {e : ℕ × ℕ} {d : Fin 25} :
    e ∈ edges x d.val ↔ e.1 < 9 ∧ e.2 < 9 ∧ point x e.1 - point x e.2 = d := by
  rw [edges_iff]
  refine and_congr_right fun hi => and_congr_right fun hj => ?_
  rw [Fin.ext_iff, Fin.val_sub, h.val hi, h.val hj, Nat.add_comm (x _)]
  have := h.bound _ hj
  rw [show 25 + x e.1 - x e.2 = 25 - x e.2 + x e.1 by omega]

end ConductorDescent.Plane
