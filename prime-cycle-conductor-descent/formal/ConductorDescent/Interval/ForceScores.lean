module

public import ConductorDescent.Interval.ForceAccept

/-!
# Averaging over the nine actual lags

An integral linear form in the six nonzero grades can
be read either before or after projection. The zero
correction is immaterial for such a form.
-/

public section

namespace ConductorDescent.Interval.Force

universe u v

open Boundary Finset Digits Third
open scoped Classical

/-- A nonnegative integral linear form on the grade counts. -/
@[expose]
def score (k m : Fin 7 → ℕ) : ℕ := total fun d => k d * m d

/-- Projected value at the quotient lag one. -/
@[expose]
def amount (p : Shape) (x y : Row) (k : Fin 7 → ℕ) : ℕ :=
  score k fun d => tally p.1 x 1 d + tally p.2 y 1 d

variable {G : Type u} [Group G] [Fintype G] {π : G →* Nine.Three} {t : G}
  {p : Shape} {a b : G → Fin 49} {ε : Bool} {m k : Fin 7 → ℕ}

/-- Value at a lag before projection. -/
@[expose]
def value (a b : G → Fin 49) (k : Fin 7 → ℕ) (t : G) : ℕ :=
  score k fun d => column (grade ∘ a) t d + column (grade ∘ b) t d

theorem value_eq (u : Uniform (pooled a b t) m) (z : k 0 = 0) :
    value a b k t = score k m * 7 := by
  simp only [value, score, total_eq, sum_mul, mul_assoc]
  refine sum_congr rfl fun d _ => ?_
  by_cases hd : d = 0
  · simp [hd, z]
  rw [← u.difference d, ite_eq_right hd, add_zero]

theorem sum_value (h : Oriented a b p ε) (n : Fintype.card G = 27)
    (onto : Function.Surjective π) (v : Valid p.1) (w : Valid p.2) (k : Fin 7 → ℕ) :
    (∑ t with π t = Multiplicative.ofAdd 1, value a (signed ε b) k t) =
      amount p (read (table π (grade ∘ a)) p.1)
        (read (table (view π ε) (grade ∘ b)) p.2) k := by
  have d := h.diagram n onto
  simp only [amount, value, score, total_eq, tally_read d.left v, tally_read d.right w]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [← mul_sum, sum_add_distrib, ← signed_mass, ← signed_grade, ← fibre_mass, ← fibre_mass]
  congr 4

end ConductorDescent.Interval.Force
