module

public import ConductorDescent.SmallNorm.UniqueEdge

/-!
# Labels reached only through a three-set

Consider a pair of rows with three projected blocks each. Four
directed edges use the first block of the second row. If that
block has three sites, a label distinct from its inverse and supplied
only by these edges has at most six hits at a lag. Its total is a subsum of the
areas of the two rectangles.
-/

public section

namespace ConductorDescent.SmallNorm

open Boundary ConductorDescent.Interval Finset

universe u

variable {k m u v : ℕ} {G : Type u} [Group G] [Fintype G] {A B : G → ℂ}
  {w : Fin 3 → ℕ} {d : ℂ}

/-- All six directions on the first row and two on the second row. -/
@[expose]
def eightEdges : Finset (Edge 3 3) :=
  univ.offDiag.disjSum ({1, 2} : Finset (Fin 3)).offDiag

private noncomputable def hit (R : PowerPartition m B w) (d : ℂ) (i j : Fin 3) (t : G) :=
  ∑ x, if R.site x = i ∧ R.site (x * t) = j ∧ R.value i / R.value j = d then 1 else 0

private theorem hit_eq (R : PowerPartition m B w) (d : ℂ) (i j : Fin 3) (t : G) :
    hit R d i j t = if R.value i / R.value j = d then
      cuts (univ.filter fun x => R.site x = i) (univ.filter fun y => R.site y = j) t else 0 := by
  by_cases h : R.value i / R.value j = d
  · simp only [hit, h, true_and, and_true, cuts, filter_filter, mem_filter, mem_univ,
      ite_true, card_filter]
  simp [hit, h]

private theorem through_zero (hk : 0 < k) (hA : IsRow k A) (hB : IsRow k B)
    (L : PowerPartition m A w) (R : PowerPartition m B ![3, u, v])
    (ne : d ≠ 1) (other : d ∉ eightEdges.image (edgeRatio L R)) (t : G) :
    powerCount m d (rowBag (correctedList A B t)) =
      (hit R d 0 1 t + hit R d 1 0 t) + (hit R d 0 2 t + hit R d 2 0 t) := by
  have first (i j : Fin 3) (diff : i ≠ j) : L.value i / L.value j ≠ d :=
    fun eq => other (mem_image.mpr ⟨.inl (i, j),
      inl_mem_disjSum.mpr (mem_offDiag.mpr ⟨mem_univ _, mem_univ _, diff⟩), eq⟩)
  have lr : R.value 1 / R.value 2 ≠ d :=
    fun eq => other (mem_image.mpr ⟨.inr (1, 2), by decide, eq⟩)
  have rl : R.value 2 / R.value 1 ≠ d :=
    fun eq => other (mem_image.mpr ⟨.inr (2, 1), by decide, eq⟩)
  rw [away_count ne, no_edge hk hA L ne first, zero_add, products, powerCount_row]
  simp only [hit, ← sum_add_distrib]
  apply sum_congr rfl
  intro x _
  simp only [at_sites hk hB R x (x * t) ne]
  generalize R.site x = i
  generalize R.site (x * t) = j
  fin_cases i <;> fin_cases j <;> simp [lr, rl]

private theorem one_side (R : PowerPartition m B w) (size : w 0 = 3)
    (diff : d⁻¹ ≠ d) (j : Fin 3) :
    let f := fun t => hit R d 0 j t + hit R d j 0 t
    (∀ t, f t ≤ 3) ∧ ((∑ t, f t) = 0 ∨ (∑ t, f t) = 3 * w j) := by
  let X := fun i => univ.filter fun x => R.site x = i
  have count (i) : (X i).card = w i := R.width i
  have three : (X 0).card = 3 := (count _).trans size
  by_cases left : R.value 0 / R.value j = d
  · have right : R.value j / R.value 0 ≠ d := by
      rw [← inv_div, left]
      exact diff
    simp only [hit_eq, left, right, ite_true, ite_false, add_zero]
    exact ⟨fun t => (cuts_sizes _ _ t).1.trans_eq three, .inr (by
      rw [cuts_sum, R.width, R.width, size])⟩
  by_cases right : R.value j / R.value 0 = d
  · simp only [hit_eq, left, right, ite_true, ite_false, zero_add]
    exact ⟨fun t => (cuts_sizes _ _ t).2.trans_eq three, .inr (by
      rw [cuts_sum, R.width, R.width, size, Nat.mul_comm])⟩
  simp [hit_eq, left, right]

/-- Up to inversion there are only two rectangles through block zero. -/
theorem contact_count (hk : 0 < k) (hA : IsRow k A) (hB : IsRow k B)
    (L : PowerPartition m A w) (R : PowerPartition m B ![3, u, v])
    (ne : d ≠ 1) (diff : d⁻¹ ≠ d) (other : d ∉ eightEdges.image (edgeRatio L R)) :
    let f := fun t => powerCount m d (rowBag (correctedList A B t))
    (∀ t, f t ≤ 6) ∧
      ((∑ t, f t) = 0 ∨ ((∑ t, f t) = 3 * u ∧ ∀ t, f t ≤ 3) ∨
        ((∑ t, f t) = 3 * v ∧ ∀ t, f t ≤ 3) ∨ (∑ t, f t) = 3 * u + 3 * v) := by
  let f := fun t => hit R d 0 1 t + hit R d 1 0 t
  let g := fun t => hit R d 0 2 t + hit R d 2 0 t
  have left : (∀ t, f t ≤ 3) ∧ ((∑ t, f t) = 0 ∨ (∑ t, f t) = 3 * u) :=
    one_side R rfl diff 1
  have right : (∀ t, g t ≤ 3) ∧ ((∑ t, g t) = 0 ∨ (∑ t, g t) = 3 * v) :=
    one_side R rfl diff 2
  simp only [through_zero hk hA hB L R ne other]
  rw [sum_add_distrib]
  refine ⟨fun t => Nat.add_le_add (left.1 t) (right.1 t), ?_⟩
  have small (h : G → ℕ) (zero : ∑ t, h t = 0) (t : G) : h t = 0 :=
    (sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp zero t (mem_univ _)
  rcases left.2 with l | l <;> rcases right.2 with r | r
  · exact .inl (by rw [l, r])
  · refine .inr (.inr (.inl ⟨?_, fun t => ?_⟩))
    · rw [l, r, zero_add]
    exact (Nat.add_le_add (small f l t).le (right.1 t))
  · refine .inr (.inl ⟨?_, fun t => ?_⟩)
    · rw [l, r, add_zero]
    exact Nat.add_le_add (left.1 t) (small g r t).le
  exact .inr (.inr (.inr (by rw [l, r])))

end ConductorDescent.SmallNorm
