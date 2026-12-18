module

public import ConductorDescent.Interval.DigitsProject
public import ConductorDescent.Interval.DigitsTelescope
import Mathlib.Algebra.BigOperators.ModEq

/-!
# The full and reduced quotient tests at forty-nine

Both tests use the same projected number of cycles at each
grade. In addition the weighted grade count vanishes modulo
forty-nine on every quotient lag.
-/

public section

namespace ConductorDescent.Interval.Digits

universe u v

open Boundary Finset
open scoped Classical

variable {G : Type u} [Fintype G] [Group G] {H : Type v} [Fintype H] [Group H]
  {a b : G → Fin 49} {π : G →* H}

theorem Admissible.projected (h : Admissible a b) (n : Fintype.card G = 27)
    (onto : Function.Surjective π) :
    ∃ m : H → Fin 7 → ℕ,
      Projected (population π univ 1) (table π a) (table π b) (fun y j => m y (grade j)) ∧
      Projected (population π univ 1) (table π (grade ∘ a)) (table π (grade ∘ b))
        (fun y d => m y d * 7) := by
  have lag (t : G) : ∃ m : Fin 7 → ℕ, (t = 1 → ∀ j, m j = 0) ∧
      (t ≠ 1 → Uniform (pooled a b t) m) := by
    by_cases ht : t = 1
    · exact ⟨0, fun _ _ => rfl, fun ne => False.elim (ne ht)⟩
    obtain ⟨f, u⟩ := h.2.2 t ht
    exact ⟨f, fun e => False.elim (ht e), fun _ => u⟩
  choose f eq using lag
  refine ⟨fun y d => ∑ t with π t = y, f t d, ?_, ?_⟩
  · exact project n onto a b (fun t j => f t (grade j)) (fun j => (eq 1).1 rfl _)
      (fun t ht => ((eq t).2 ht).lag)
  have p := project n onto (grade ∘ a) (grade ∘ b) (fun t j => f t j * 7)
    (fun j => by rw [(eq 1).1 rfl, zero_mul]) (fun t ht => ((eq t).2 ht).difference)
  simpa only [← sum_mul] using p

private theorem grade_weights (e : G → Fin 49) (t : G) :
    (∑ d, column (grade ∘ e) t d * d.val) = weight e t := by
  simp only [column, sum_mul, ite_mul, one_mul, zero_mul]
  rw [sum_comm]
  simp [weight, diff, grade_sub]

private theorem expand_mass (π : G →* H) (e : G → Fin 49) (y : H) :
    (∑ d, mass (table π (grade ∘ e)) y d * d.val) =
      ∑ t with π t = y, weight e t := by
  simp only [← fibre_mass, sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun t _ => grade_weights e t

theorem Admissible.weighted_mass (h : Admissible a b) (π : G →* H) (y : H) :
    (∑ d, (mass (table π (grade ∘ a)) y d + mass (table π (grade ∘ b)) y d) * d.val) ≡
      0 [MOD 49] := by
  simp only [add_mul, sum_add_distrib, expand_mass]
  rw [← sum_add_distrib]
  exact Nat.ModEq.sum_zero fun t _ => h.weighted t

end ConductorDescent.Interval.Digits
