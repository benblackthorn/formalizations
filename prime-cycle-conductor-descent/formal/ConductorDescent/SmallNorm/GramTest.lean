module

public import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Ring

/-!
# Detecting one coefficient among three columns

Subtract the mean of a column and clear the denominator seven.
The corresponding inner products form an integral Gram matrix.
When the determinant is nonzero modulo nineteen, a cofactor
combination isolates the first coefficient of a multiplicative
relation modulo constants on a group of order nineteen.
-/

public section

namespace ConductorDescent.SmallNorm

open Finset

universe u

variable {G : Type u} [CommGroup G] [Fintype G]

/-- Inner product after projecting away constants and clearing seven. -/
@[expose]
def centered (P Q : Fin 7 → ℤ) : ℤ :=
  ∑ i, (7 * P i - ∑ j, P j) * Q i

/-- The determinant of the Gram matrix for the three centered columns,
with each inner product multiplied by seven. -/
@[expose]
def gramDet (P Q R : Fin 7 → ℤ) : ℤ :=
  (centered Q Q * centered R R - centered Q R * centered R Q) * centered P P +
  (centered P R * centered R Q - centered P Q * centered R R) * centered Q P +
  (centered P Q * centered Q R - centered P R * centered Q Q) * centered R P

private theorem isolate (P Q R : Fin 7 → ℤ) :
    ∃ L : Fin 7 → ℤ, ∑ i, L i = 0 ∧ ∑ i, L i * P i = gramDet P Q R ∧
      ∑ i, L i * Q i = 0 ∧ ∑ i, L i * R i = 0 := by
  let a := centered Q Q * centered R R - centered Q R * centered R Q
  let b := centered P R * centered R Q - centered P Q * centered R R
  let c := centered P Q * centered Q R - centered P R * centered Q Q
  let C (X : Fin 7 → ℤ) (i : Fin 7) := 7 * X i - ∑ j, X j
  let L := fun i => a * C P i + b * C Q i + c * C R i
  have zero (X : Fin 7 → ℤ) : ∑ i, C X i = 0 := by
    simp [C, sum_sub_distrib, ← mul_sum]
  have eq (X : Fin 7 → ℤ) :
      ∑ i, L i * X i = a * centered P X + b * centered Q X + c * centered R X := by
    simp only [L, add_mul, mul_assoc, sum_add_distrib, ← mul_sum]
    rfl
  refine ⟨L, ?_, eq P, ?_, ?_⟩
  · simp only [L, sum_add_distrib, ← mul_sum, zero, mul_zero, add_zero]
  · rw [eq]
    unfold a b c
    ring
  rw [eq]
  unfold a b c
  ring

omit [Fintype G] in
private theorem powers (x : G) (L : Fin 7 → ℤ) :
    x ^ (∑ i, L i) = ∏ i, x ^ L i := by
  suffices ∀ S : Finset (Fin 7), x ^ (∑ i ∈ S, L i) = ∏ i ∈ S, x ^ L i from this _
  intro S
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih => rw [sum_insert ha, prod_insert ha, zpow_add, ih]

theorem detect_column (size : Fintype.card G = 19) {P Q R : Fin 7 → ℤ}
    (indep : gramDet P Q R % 19 ≠ 0) {x y z v : G}
    (test : ∀ i, x ^ P i * y ^ Q i * z ^ R i = v) : x = 1 := by
  obtain ⟨L, zero, first, second, third⟩ := isolate P Q R
  have hit : x ^ gramDet P Q R = 1 := by
    calc
      _ = x ^ (∑ i, L i * P i) * y ^ (∑ i, L i * Q i) * z ^ (∑ i, L i * R i) := by
        rw [first, second, third, zpow_zero, zpow_zero, mul_one, mul_one]
      _ = v ^ (∑ i, L i) := by
        rw [powers, powers y, powers z, powers v, ← prod_mul_distrib, ← prod_mul_distrib]
        apply prod_congr rfl
        intro i _
        simp only [mul_comm (L i), zpow_mul, ← mul_zpow, test]
      _ = 1 := by rw [zero, zpow_zero]
  by_contra ne
  have prime : (Fintype.card G).Prime := by rw [size]; decide
  have ord := ((Nat.dvd_prime prime).mp (orderOf_dvd_card (x := x))).resolve_left
    (fun e => ne (orderOf_eq_one_iff.mp e))
  have dv := Int.emod_eq_zero_of_dvd (orderOf_dvd_iff_zpow_eq_one.mpr hit)
  rw [ord, size] at dv
  exact indep dv

end ConductorDescent.SmallNorm
