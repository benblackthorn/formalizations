module

public import ConductorDescent.Applications.PentagonCoefficient
public import ConductorDescent.Applications.PentagonLayout
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Counting bounded vectors by a product

Give each coordinate a positive or zero weight. The generating
function is the product of the short geometric sums for the
individual coordinates. A base of two raised to one more than
the total capacity suffices for all coefficients.
-/

public section

namespace ConductorDescent.Pentagon.Count

open Grid


/-- Short product over an initial interval. -/
@[expose]
def multiply (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 1
  | n+1 => multiply f n * f n

theorem multiply_eq (f : ℕ → ℕ) (m : ℕ) :
    multiply f m = ∏ i ∈ Finset.range m, f i := by
  induction m with
  | zero => simp [multiply]
  | succ m ih => rw [multiply, ih, Finset.prod_range_succ]

/-- The vectors with componentwise bounds d. -/
@[expose]
def box (m : ℕ) (d : ℕ → ℕ) :=
  Fintype.piFinset (fun i : Fin m => Finset.range (d i+1))

/-- Value of the linear constraint. -/
@[expose]
def cost {m : ℕ} (w : ℕ → ℕ) (x : Fin m → ℕ) :=
  ∑ i, x i * w i

/-- The bounded vectors with prescribed value. -/
@[expose]
def choices (m : ℕ) (d w : ℕ → ℕ) (z : ℕ) :=
  (box m d).filter (fun x => cost w x = z)

/-- Product of geometric sums at the base B. -/
@[expose]
def series (m B : ℕ) (d w : ℕ → ℕ) :=
  multiply (fun i => total (fun a => B^(a*w i)) (d i+1)) m

/-- For a base larger than the number of vectors, the coefficient at z. -/
@[expose]
def ways (m B : ℕ) (d w : ℕ → ℕ) (z : ℕ) := (series m B d w / B^z) % B

theorem series_eq (m B : ℕ) (d w : ℕ → ℕ) :
    series m B d w = ∑ x ∈ box m d, B^(cost w x) := by
  rw [series, multiply_eq, ← Fin.prod_univ_eq_prod_range]
  simp only [total_eq]
  rw [Finset.prod_univ_sum (fun i : Fin m => Finset.range (d i+1))
    (fun i a => B^(a*w i))]
  exact Finset.sum_congr rfl fun x _ => Finset.prod_pow_eq_pow_sum _ _ _

private theorem box_bound (m : ℕ) (d : ℕ → ℕ) :
    (box m d).card ≤ 2^(total d m) := by
  rw [box, Fintype.card_piFinset, total_eq, ← Fin.sum_univ_eq_sum_range,
    ← Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_le_prod fun i _ => by
    rw [Finset.card_range]
    exact Nat.lt_two_pow_self

theorem card_choices {m B : ℕ} {d : ℕ → ℕ} (w : ℕ → ℕ) (z : ℕ)
    (hb : 2^(total d m) < B) : (choices m d w z).card = ways m B d w z := by
  rw [choices, ways, series_eq]
  exact (coefficient ((box_bound _ _).trans_lt hb) _ _).symm

end ConductorDescent.Pentagon.Count
