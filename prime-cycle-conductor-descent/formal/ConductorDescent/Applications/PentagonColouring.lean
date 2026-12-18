module

public import ConductorDescent.Applications.PentagonGenerating
import ConductorDescent.Applications.PentagonRanges

/-!
# The mass and the five projected counts

Use the size of a time column in the low digit of a single
linear constraint. Use a weighted sum of the five projected
counts in the higher places.
-/

public section

namespace ConductorDescent.Pentagon.Count

open Grid


/-- The count at colour a in a single time column. -/
@[expose]
def projected (q : ℕ) (f : ℕ → ℕ) (a : ℕ) := total (fun i => f (5*i+a)) q

/-- Read the five terms as a sum of five numbers. -/
theorem five (f : ℕ → ℕ) :
    ∑ a ∈ Finset.range 5, f a = f 0 + f 1 + f 2 + f 3 + f 4 := by
  simp [Finset.sum_range_succ]

theorem colour_sum (q : ℕ) (f g : ℕ → ℕ) :
    ∑ d ∈ Finset.range (5*q), f d * g (d%5) =
      ∑ a ∈ Finset.range 5, projected q f a * g a := by
  rw [Nat.mul_comm 5 q, segments, Finset.sum_comm]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [projected, total_eq, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Nat.mul_comm i 5, Nat.mul_add_mod, Nat.mod_eq_of_lt (Finset.mem_range.mp ha)]

theorem projected_total (q : ℕ) (f : ℕ → ℕ) :
    ∑ a ∈ Finset.range 5, projected q f a = total f (5*q) := by
  simpa only [Nat.mul_one, total_eq] using (colour_sum q f (fun _ => 1)).symm

theorem cost_eq (q B : ℕ) (f g : ℕ → ℕ) :
    cost (fun d => 1 + B*g (d%5)) (fun d : Fin (5*q) => f d) =
      total f (5*q) + B * (∑ a ∈ Finset.range 5, projected q f a * g a) := by
  rw [cost, Fin.sum_univ_eq_sum_range (fun d => f d * (1+B*g (d%5))),
    ← colour_sum, total_eq, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun d _ => by
    rw [Nat.mul_add, Nat.mul_one, Nat.mul_left_comm (f d)]

end ConductorDescent.Pentagon.Count
