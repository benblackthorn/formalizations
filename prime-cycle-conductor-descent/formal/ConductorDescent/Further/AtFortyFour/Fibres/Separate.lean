module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Finset.NatAntidiagonal
import Mathlib.Tactic.Ring

/-!
# Initial coefficients of a product in a reduced ring

Multiply the coefficient of degree i + j by the single summand of
interest. Every other term contains a product of smaller total degree.
-/

public section

namespace ConductorDescent.FortyFour

open Finset

theorem separate {R : Type*} [CommSemiring R] (sq : ∀ r : R, r ^ 2 = 0 → r = 0)
    (u v : ℕ → R) {n : ℕ}
    (h : ∀ k < n, ∑ a ∈ antidiagonal k, u a.1 * v a.2 = 0)
    (i j : ℕ) (bound : i + j < n) : u i * v j = 0 := by
  suffices aux : ∀ k < n, ∀ a b, a + b = k → u a * v b = 0 from
    aux _ bound i j rfl
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro small a b eq
    apply sq
    have prod := congrArg (fun z => z * (u a * v b)) (h k small)
    rw [zero_mul, sum_mul, sum_eq_single_of_mem (a, b) (mem_antidiagonal.mpr eq)] at prod
    · rw [pow_two]; exact prod
    rintro ⟨c, d⟩ mem ne
    change u c * v d * (u a * v b) = 0
    have he : c + d = k := mem_antidiagonal.mp mem
    have cases : c < a ∨ d < b := by
      by_contra! bad
      exact ne (Prod.ext (by dsimp; omega) (by dsimp; omega))
    rcases cases with lt | lt
    · have van := ih (c + b) (by omega) (by omega) c b rfl
      calc
        _ = (u c * v b) * (u a * v d) := by ring
        _ = 0 := by rw [van, zero_mul]
    · have van := ih (a + d) (by omega) (by omega) a d rfl
      calc
        _ = (u a * v d) * (u c * v b) := by ring
        _ = 0 := by rw [van, zero_mul]

end ConductorDescent.FortyFour
