module

public import ConductorDescent.Interval.DigitsMask
import ConductorDescent.Interval.CrossTotals
import ConductorDescent.Interval.GramCases
import ConductorDescent.Interval.StarCases

/-!
# Parity tests with one, two or three selected slots

The crossing count is the number of exits. Entrances are
equinumerous. For a compatible binary mask twice the pooled
crossing count is a sum of complete nonzero grade columns.
-/

public section

namespace ConductorDescent.Interval.Digits

universe u v

open Boundary Finset
open scoped Classical

variable {G : Type u} [Fintype G] [Group G] {a b : G → Fin 49} {m r : Fin 7 → ℕ}
  {e : Fin 7 → Bool}

theorem Admissible.divides (h : Admissible a b) {d : Fin 7} (ne : d ≠ 0)
    (t : G) : 7 ∣ column (grade ∘ a) t d + column (grade ∘ b) t d := by
  by_cases ht : t = 1
  · simp [ht, column, ne.symm]
  obtain ⟨f, hf⟩ := h.2.2 t ht
  have eq := hf.difference d
  rw [ite_eq_right ne, add_zero] at eq
  rw [eq]
  exact dvd_mul_left _ _

theorem Admissible.crossings (h : Admissible a b)
    (left : Uniform (adjoin a) m) (right : Uniform (adjoin b) r)
    (zero : e 0 = false) (x : Accepts m e) (y : Accepts r e)
    (t : G) : 7 ∣ cross (selected a e) t + cross (selected b e) t := by
  apply (show Nat.Coprime 7 2 by decide).dvd_of_dvd_mul_left
  rw [mul_add, ← left.selected_cross x, ← right.selected_cross y, ← sum_add_distrib]
  refine dvd_sum fun d _ => ?_
  by_cases ed : e d = true
  · rw [ite_eq_left ed, ite_eq_left ed]
    exact h.divides (fun eq => by simp [eq, zero] at ed) t
  simp [ed]

omit [Group G] in
theorem Four.part_le (h : Four m) (z : e 0 = false) : part m e ≤ 3 := by
  have le : part m e + m 0 ≤ ∑ i, m i := by
    rw [part, ← sum_erase_add _ _ (mem_univ (0 : Fin 7)), z,
      ite_eq_right (by decide : false ≠ true), add_zero]
    conv_rhs => rw [← sum_erase_add _ _ (mem_univ (0 : Fin 7))]
    exact Nat.add_le_add_right (sum_le_sum fun _ _ => by split <;> simp) _
  rw [h.1] at le
  have := h.2
  omega

/-- Allowed slot counts, given in increasing order. -/
@[expose]
def Sizes (i j : ℕ) : Prop :=
  i = 0 ∧ (j = 0 ∨ j = 2) ∨ i = 2 ∧ (j = 2 ∨ j = 3)

private theorem test (n : Fintype.card G = 27) {S T : Finset G} {i j : ℕ}
    (s : S.card = i * 7) (t : T.card = j * 7) (le : i ≤ j) (hi : j ≤ 3)
    (dvd : ∀ g, 7 ∣ cross S g + cross T g) : Sizes i j := by
  by_contra bad
  unfold Sizes at bad
  rcases show i = 0 ∨ i = 1 ∨ i = 3 by omega with u | u | u
  · exact one_row_even (by decide) n (by omega) (by omega) dvd
  · rcases show j = 1 ∨ j = 2 ∨ j = 3 by omega with v | v | v
    · exact Gram.no_symmetric (by decide) (.inr ⟨by decide, n⟩) (by omega) (by omega) dvd
    · exact Star.no_mixed n (by omega) (by omega) dvd
    exact both_large (by decide) n (.inl (by omega)) (by omega) dvd
  exact both_large (by decide) n (.inr (by omega)) (by omega) dvd

theorem Admissible.sizes (h : Admissible a b) (n : Fintype.card G = 27)
    (left : Uniform (adjoin a) m) (right : Uniform (adjoin b) r)
    (zero : e 0 = false) (x : Accepts m e) (y : Accepts r e) :
    Sizes (part m e) (part r e) ∨ Sizes (part r e) (part m e) := by
  have dv := h.crossings left right zero x y
  rcases le_total (part m e) (part r e) with le | le
  · exact .inl (test n (left.selected_card zero) (right.selected_card zero) le
      ((right.four n).part_le zero) dv)
  exact .inr (test n (right.selected_card zero) (left.selected_card zero) le
    ((left.four n).part_le zero) (fun g => by rw [add_comm]; exact dv g))

end ConductorDescent.Interval.Digits
