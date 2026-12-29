module

public import BHP3LevelCross
public import BHC5BalanceTensor

import Mathlib.Data.Fintype.EquivFin

public section

/-! A balanced fifth-root array of order 25 needs no separately
selected primitive corner. The final positivity test is conditional. -/
noncomputable section
open BHP3Rect Butson.SheetMeasure
open scoped ComplexConjugate
namespace Butson.PrescribedFixture

variable {I : Type} {H : Matrix I I ℂ}

private theorem flat_cross (hh : ∀ i j, H i j ^ 5 = 1)
    (k : ℕ) (hk : 0 < k) (lt : k < 5) (r c : I → ℂ)
    (e : ∀ i j, (r i * H i j * c j) ^ k = 1) (i a j b : I) :
    H i j * H a b = H a j * H i b := by
  obtain ⟨u, v, inv⟩ : ∃ u v : ℕ, k * u = 5 * v + 1 := by
    have hk4 : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by
      have le4 : k ≤ 4 := Nat.le_of_lt_succ lt
      by_cases e4 : k = 4
      · exact Or.inr (Or.inr (Or.inr e4))
      have le3 : k ≤ 3 := Nat.le_of_lt_succ (lt_of_le_of_ne le4 e4)
      by_cases e3 : k = 3
      · exact Or.inr (Or.inr (Or.inl e3))
      have le2 : k ≤ 2 := Nat.le_of_lt_succ (lt_of_le_of_ne le3 e3)
      by_cases e2 : k = 2
      · exact Or.inr (Or.inl e2)
      have le1 : k ≤ 1 := Nat.le_of_lt_succ (lt_of_le_of_ne le2 e2)
      exact Or.inl (le_antisymm le1 hk)
    rcases hk4 with h | h | h | h <;> subst k
    · exact ⟨1, 0, rfl⟩
    · exact ⟨3, 1, rfl⟩
    · exact ⟨2, 1, rfl⟩
    · exact ⟨4, 3, rfl⟩
  let R := fun x => r x ^ (k * u)
  let C := fun y => c y ^ (k * u)
  have one (x y : I) : R x * H x y * C y = 1 := by
    have hh' : H x y ^ (k * u) = H x y := by
      rw [inv, pow_succ, pow_mul, hh, one_pow, one_mul]
    have eq : (r x * H x y * c y) ^ (k * u) = 1 := by rw [pow_mul, e, one_pow]
    rw [mul_pow, mul_pow, hh'] at eq
    exact eq
  calc
    _ = H i j * H a b * (R a * H a j * C j) * (R i * H i b * C b) := by
      simp only [one, mul_one]
    _ = H a j * H i b * (R i * H i j * C j) * (R a * H a b * C b) := by ring
    _ = H a j * H i b := by simp only [one, mul_one]

variable [Fintype I] [DecidableEq I]

theorem least_five (hh : ∀ i j, H i j ^ 5 = 1) (hb : Physical.Balanced H)
    (h25 : Fintype.card I = 25) : IsLeast (Level.attainable H) 5 := by
  constructor
  · refine ⟨by decide, fun _ => 1, fun _ => 1, fun _ => by simp, fun _ => by simp, ?_⟩
    intro i j
    rw [one_mul, mul_one, hh]
  rintro k ⟨hk, r, c, _, _, e⟩
  by_contra small
  let f : I ≃ Fin 25 := Fintype.equivFinOfCardEq (α := I) h25
  let i := f.symm 0
  let a := f.symm 1
  have ne : i ≠ a := fun h => (by decide : (0 : Fin 25) ≠ 1) (f.symm.injective h)
  have prod : (∑ j, H i j * conj (H a j)) * H a a =
      (∑ j, H a j * conj (H a j)) * H i a := by
    rw [Finset.sum_mul, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    calc
      _ = H i j * H a a * conj (H a j) := by ring
      _ = H a j * conj (H a j) * H i a := by
        rw [flat_cross hh k hk (lt_of_not_ge small) r c e i a j a]; ring
  rw [hb.rows i a, ite_eq_right ne, zero_mul, hb.rows a a, ite_eq_left rfl, h25] at prod
  have nz : H i a ≠ 0 := by
    intro h
    have t := hb.flat i a
    rw [h, zero_mul] at t
    exact zero_ne_one t
  exact (mul_ne_zero (by norm_num : ((25 : ℕ) : ℂ) ≠ 0) nz) prod.symm

end Butson.PrescribedFixture
end
