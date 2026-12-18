module

public import ConductorDescent.Interval.Small.SeptetPositiveShape
import ConductorDescent.SmallNorm.PrimeChanges

/-!
# Overlap of a label class with its translates
-/

public section

namespace ConductorDescent.Interval.Small.Septet

open Boundary SmallNorm Finset Strict Time Further.Range
open scoped Classical

universe u

variable {k p q r m : ℕ} {G : Type u} [Group G] [Fintype G] {A B : G → ℂ}
    {X Y : Multiset ℂ} {L : List ℕ} {t : G}


/-- Occurrences of one label fixed by a shift. -/
@[expose]
noncomputable def overlap (m : ℕ) (A : G → ℂ) (z : ℂ) (t : G) : ℕ :=
  ∑ x, if A x ^ m = z ∧ A (x * t) ^ m = z then 1 else 0

variable {z : ℂ}

theorem overlap_sum (m : ℕ) (A : G → ℂ) (z : ℂ) :
    ∑ t, overlap m A z t = powerCount m z (rowBag A) * powerCount m z (rowBag A) := by
  rw [powerCount_row, sum_mul]
  unfold overlap
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  by_cases yes : A x ^ m = z
  · simp only [yes, true_and, ite_true, one_mul]
    exact Equiv.sum_comp (Equiv.mulLeft x) (fun y => if A y ^ m = z then (1 : ℕ) else 0)
  simp [yes]

theorem overlap_inv (m : ℕ) (A : G → ℂ) (z : ℂ) (t : G) :
    overlap m A z t⁻¹ = overlap m A z t := by
  unfold overlap
  rw [← Equiv.sum_comp (Equiv.mulRight t)]
  simp [and_comm]

theorem double_ne (n : Fintype.card G = 7) (ne : t ≠ 1) : t ^ 2 ≠ 1 := by
  intro eq
  have h := orderOf_dvd_of_pow_eq_one eq
  rw [full_order (by rw [n]; decide) ne, n] at h
  exact (by decide : ¬7 ∣ 2) h

theorem overlap_lt (n : Fintype.card G = 7) (ne : t ≠ 1)
    (pos : 0 < powerCount m z (rowBag A)) (low : powerCount m z (rowBag A) < 7) :
    overlap m A z t < powerCount m z (rowBag A) := by
  let S := univ.filter fun x => A x ^ m = z
  let T := S.filter fun x => A (x * t) ^ m = z
  have sc : S.card = powerCount m z (rowBag A) := (power_sites ..).symm
  have tc : T.card = overlap m A z t := by
    unfold T S
    rw [filter_filter, card_filter]
    rfl
  by_contra! bad
  have eq : T = S := eq_of_subset_of_card_le (filter_subset ..) (sc.trans_le (bad.trans_eq tc.symm))
  have h : orderOf t ∣ S.card := stable_card S fun x hx =>
    mem_filter.mpr ⟨mem_univ _,(mem_filter.mp (show x ∈ T by rwa [eq])).2⟩
  rw [full_order (by rw [n]; decide) ne, n, sc] at h
  exact low.not_ge (Nat.le_of_dvd pos h)

end ConductorDescent.Interval.Small.Septet
