module

public import ConductorDescent.Interval.DigitsAlone
public import ConductorDescent.Interval.DigitsBundleCells

/-!
# Every populated difference needs three incidences

Decompose the grade column into rectangles and count the
incidences meeting a mark. The time moment forbids exactly
one such incidence. The two rectangle obstructions then rule
out sizes one and two.
-/

public section

namespace ConductorDescent.Interval.Digits

universe u v

open Boundary Finset
open scoped Classical

variable {G : Type u} [Fintype G] [Group G] {a b : G → Fin 49}
  {m r : Fin 7 → ℕ} {d : Fin 7}

/-- Number of directed incidences for a fixed grade difference. -/
@[expose]
def edges (m : Fin 7 → ℕ) (d : Fin 7) : ℕ := ∑ j, m j * m (j - d)

private theorem mark_total (m : Fin 7 → ℕ) (d : Fin 7) :
    (∑ j, ((if j = 0 then 1 else 0) * m (j - d) +
      (if j - d = 0 then 1 else 0) * m j)) = m d + m (-d) := by
  simp [sum_add_distrib, ite_mul, sub_eq_zero, add_comm]

theorem Uniform.bundle (h : Uniform (adjoin a) m) (ne : d ≠ 0) :
    Bundle (fun t => column (grade ∘ a) t d) (edges m d) (m d + m (-d)) := by
  let w (j : Fin 7) := cuts (sites (grade ∘ a) j) (sites (grade ∘ a) (j - d))
  have eq : (fun t => column (grade ∘ a) t d) = ∑ j, w j := by
    ext t
    simp only [column_cuts, Finset.sum_apply, w]
  rw [eq, edges, ← mark_total]
  apply Bundle.sum
  intro j
  refine rectangle (h.grades j) (h.grades (j - d)) ?_
  by_cases hj : j = 0
  · simp [hj, ne]
  simp [hj]
  split <;> omega

theorem Admissible.edges (h : Admissible a b) (n : Fintype.card G = 27)
    (left : Uniform (adjoin a) m) (right : Uniform (adjoin b) r) (ne : d ≠ 0) :
    edges m d + edges r d = 0 ∨ 3 ≤ edges m d + edges r d := by
  have e := h.marked n left right ne
  rw [add_assoc (_ + _)] at e
  apply Bundle.long n ((left.bundle ne).add (right.bundle ne)) e
  intro t
  change 7 ∣ column (grade ∘ a) t d + column (grade ∘ b) t d
  by_cases ht : t = 1
  · simp [ht, column, ne.symm]
  obtain ⟨f, hf⟩ := h.2.2 t ht
  have eq := hf.difference d
  rw [ite_eq_right ne, add_zero] at eq
  rw [eq]
  exact dvd_mul_left _ _

end ConductorDescent.Interval.Digits
