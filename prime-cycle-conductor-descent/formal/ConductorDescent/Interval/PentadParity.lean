module

public import ConductorDescent.Interval.PentadProject

/-!
# Parity of internal totals

Inverse lags give reflected difference vectors. In particular,
if all vectors over the identity are symmetric, every total there
is even because the kernel has odd order.
-/

public section

namespace ConductorDescent.Interval.Pentad

open Finset Digits
open scoped Classical

universe u

variable {G : Type u} [Group G] [Fintype G] {A B : G → Fin 5} {π : G →* Two}

theorem column_inv (A : G → Fin 5) (t : G) (d : Fin 5) :
    column A t⁻¹ d = column A t (-d) := by
  unfold column
  rw [← Equiv.sum_comp (Equiv.mulRight t) (fun x =>
    if A x - A (x*t⁻¹) = d then (1 : ℕ) else 0)]
  simp [← neg_eq_iff_eq_neg,neg_sub]

private theorem reflected {r : Row} (h : r.symmetric = true) (i : Fin 5) :
    r.get (-i) = r.get i := by
  simp only [Row.symmetric,Bool.and_eq_true,beq_iff_eq] at h
  fin_cases i
  · rfl
  · exact h.1.symm
  · exact h.2.symm
  · exact h.2
  exact h.1

private theorem even (h : Halves π) (f : G → ℕ)
    (same : ∀ t ∈ Even.lifts π 1, f t⁻¹ = f t) :
    (∑ t ∈ Even.lifts π 1, f t) % 2 = 0 := by
  let e := Fintype.equivFin G
  let p := fun t => e t < e t⁻¹
  let s := Even.lifts π 1
  have inv (t : G) : t⁻¹ ∈ s ↔ t ∈ s := by simp [s,Even.mem_lifts]
  have split (t : G) (ht : t ∈ s) : p t ↔ ¬p t⁻¹ := by
    simp only [p,inv_inv,not_lt]
    exact ⟨le_of_lt,fun l => lt_of_le_of_ne l fun eq => h.paired ht (e.injective eq)⟩
  have equal : (∑ t ∈ s with p t, f t) = ∑ t ∈ s with ¬p t, f t := by
    refine sum_equiv (Equiv.inv G) ?_ ?_
    · intro t
      simp only [mem_filter,Equiv.inv_apply,inv]
      exact and_congr_right (split t)
    intro t ht
    exact (same t (mem_filter.mp ht).1).symm
  rw [← sum_filter_add_sum_filter_not s p f,equal]
  omega

theorem parity (h : Halves π) (n : Fintype.card G = 18)
    (same : ∀ t ∈ Even.lifts π 1, (columnRow A B t).symmetric = true)
    (i : Fin 5) : (total (pack π A) (pack π B) false).get i % 2 = 0 := by
  rw [total_get n]
  refine even h _ fun t ht => ?_
  rw [get_columnRow,column_inv,column_inv,← get_columnRow]
  exact reflected (same t ht) _

end ConductorDescent.Interval.Pentad
