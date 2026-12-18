module

public import ConductorDescent.Interval.PrismTransfer

/-!
# Sum of the seven powers

Orthogonality retains only the seven products from
equal colours. The two zero-frequency values cancel
because every fibre has the same size.
-/

public section

namespace ConductorDescent.Interval.Prism

universe u v

open Finset Digits

/-- Sum of the powers before applying the colour transform. -/
@[expose]
noncomputable def energy (A : Grid) (i : Fin 7) : R :=
  ∑ c, value A i c * dual A i c

theorem cross_sum (A B : Grid) (i : Fin 7) :
    (∑ j, direct A i j * reverse B i j) = 7 * ∑ c, value A i c * dual B i c := by
  simp only [direct, reverse, sum_mul, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun c _ => ?_
  rw [sum_comm]
  have aux (d : Fin 7) :
      (∑ j, chi j d * value A i d * (chi (-j) c * dual B i c)) =
        (if d = c then 7 else 0) * (value A i d * dual B i c) := by
    rw [← orthogonal, sum_mul]
    exact sum_congr rfl fun _ _ => by ring
  simp [aux, ite_mul]

theorem parseval (A : Grid) (i : Fin 7) :
    (∑ j, power (entry A i j)) = 7 * energy A i :=
  cross_sum A A i

variable {A : Grid} {D : Strip} {m : Fin 7 → ℕ}

theorem together (a : Frame 9 m A D) (e : Sparse m) (y : Nine.Three) :
    D y 0 + D y 1 = 9 := by
  rw [← a.size y, ← sum_subset (subset_univ ({0,1} : Finset (Fin 7)))]
  · rw [sum_pair (by decide : (0 : Fin 7) ≠ 1)]
  intro i _ ne
  simp only [mem_insert, mem_singleton, not_or] at ne
  simp [a.fold, empty a e ne.1 ne.2]

private theorem split (a : Frame 9 m A D) (e : Sparse m)
    (f : Nine.Three → R) (z : ∑ y, f y = 0) :
    (∑ c, ∑ y, f y * (A y (join 0 c) : R)) +
      (∑ c, ∑ y, f y * (A y (join 1 c) : R)) = 0 := by
  rw [sum_comm]
  conv_lhs => rhs; rw [sum_comm]
  simp only [← sum_add_distrib, ← mul_sum, ← Nat.cast_sum, ← a.fold, ← mul_add,
    ← Nat.cast_add, together a e, ← sum_mul, z, zero_mul]

theorem cancel (a : Frame 9 m A D) (e : Sparse m) :
    direct A 0 0 = -direct A 1 0 ∧ reverse A 0 0 = -reverse A 1 0 := by
  have z : ∀ c, chi 0 c = 1 := by decide +kernel
  have l : direct A 0 0 + direct A 1 0 = 0 := by
    simp only [direct, z, one_mul, value]
    apply split a e
    rw [← (Multiplicative.ofAdd : Fin 3 ≃ Nine.Three).sum_comp tau, Fin.sum_univ_three]
    decide +kernel
  have r : reverse A 0 0 + reverse A 1 0 = 0 := by
    simp only [reverse, neg_zero, z, one_mul, dual]
    apply split a e
    rw [← (Multiplicative.ofAdd : Fin 3 ≃ Nine.Three).sum_comp (fun y => tau y⁻¹),
      Fin.sum_univ_three]
    decide +kernel
  exact ⟨eq_neg_of_add_eq_zero_left l,eq_neg_of_add_eq_zero_left r⟩

theorem origin (a : Frame 9 m A D) (e : Sparse m) :
    power (entry A 0 0) = power (entry A 1 0) := by
  simp only [power, entry, (cancel a e).1, (cancel a e).2, neg_mul_neg]

end ConductorDescent.Interval.Prism
