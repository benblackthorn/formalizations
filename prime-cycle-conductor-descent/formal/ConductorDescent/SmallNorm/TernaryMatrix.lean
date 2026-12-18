module

public import ConductorDescent.SmallNorm.TernaryProducts
public import ConductorDescent.SmallNorm.TernaryChecksum

/-!
# Lag sums from the matrix of weights

Form the matrix on the eleven occurrences, so all its entries are
known before reading the word. The constant-character matrix has
the same entries for every choice of fifth-root exponents.
-/

public section

namespace ConductorDescent.SmallNorm.Time.Eleven.Ternary

open Boundary Finset Ten.Fibre Fin.CommRing

universe u

variable {G : Type u} [Group G] {A : G → ℂ} {r : ℕ}

/-- Weights on pairs of template occurrences for one setting and comparison. -/
@[expose]
def matrix (n k m : ℕ) : ℕ → ℕ → ℕ :=
  fun x y => weight m (valueAt n k x) (valueAt n k y)

theorem matrix_first (n k : ℕ) : matrix n k 0 = matrix n 0 0 := by
  funext x y
  rw [matrix, valueAt, valueAt, main_tuned, matrix, valueAt, valueAt, main_tuned]

/-- Sum the matrix entries of the eleven ordered pairs at the specified lag. -/
@[expose]
def count (M : ℕ → ℕ → ℕ) (p : Equiv.Perm (Fin 11)) (j : Fin 10) :=
  ∑ i, M (atTime p i).val (atTime p (i + lag j)).val

theorem count_bound (n k m : ℕ) (p : Equiv.Perm (Fin 11)) (j : Fin 10) :
    count (matrix n k m) p j ≤ 66 := by
  unfold count
  calc
    _ ≤ ∑ _i : Fin 11, 6 := sum_le_sum fun i _ => weight_small m _ _
    _ = _ := by simp

theorem count_reverse (M : ℕ → ℕ → ℕ) (p : Equiv.Perm (Fin 11)) (j : Fin 5) :
    count M p (back j) =
      ∑ i, M (atTime p (i + lag (front j))).val (atTime p i).val := by
  rw [count, back_eq, lag_opp, ← Equiv.sum_comp (Equiv.addRight (lag (front j)))]
  simp only [Equiv.coe_addRight, add_neg_cancel_right]

theorem Candidate.weight (c : Candidate A) (hr : r ≠ 0) (row : IsRow r A)
    (i j : Fin 11) (m : ℕ) :
    term c.z c.w (fromSite c.e c.x A i * star (fromSite c.e c.x A j)) m =
      matrix c.n c.ticket m (atTime c.p i).val (atTime c.p j).val := by
  have unit : fromSite c.e c.x A j * star (fromSite c.e c.x A j) = 1 := by
    change A _ * star (A _) = 1
    rw [star_eq_inv hr (row _), mul_inv_cancel₀ (letter_ne_zero hr (row _))]
  rw [c.at_time j] at unit
  rw [c.at_time i, c.at_time j, matrix]
  refine product_weight c.fifth c.third unit ?_ m
  rw [valueAt_class, valueAt_class]
  exact c.distinct _ (label_mem c.small _) _ (label_mem c.small _)

variable [Fintype G]

theorem Candidate.count (c : Candidate A) (hr : r ≠ 0) (row : IsRow r A)
    (j : Fin 10) (m : ℕ) :
    weighted A (c.e (lag j)) c.z c.w m =
      (Ternary.count (matrix c.n c.ticket m) c.p j : ZMod 7) + alpha m 0 := by
  rw [weighted_count A c.clock c.x _ c.fifth c.third, Ternary.count, Nat.cast_sum]
  simp only [c.weight hr row]

theorem Candidate.packed (c : Candidate A) (hr : r ≠ 0) (row : IsRow r A) (m : ℕ) :
    encode (number 16384 (Ternary.count (matrix c.n c.ticket m) c.p)) (alpha m 0) =
      number 16384 (fun j => digit (weighted A (c.e (lag j)) c.z c.w m)) := by
  rw [encode_eq (count_bound _ _ _ _) (mark_small _)]
  simp only [c.count hr row]

end ConductorDescent.SmallNorm.Time.Eleven.Ternary
