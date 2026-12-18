module

public import ConductorDescent.Interval.LastDomination

/-!
# When at most three nonidentity ratios occur

Each occurrence of the frequent label either agrees with
its translate or lands in a class indexed by one of the
few available ratios. Summing over the two rows gives a
lower bound for the pooled agreements.
-/

public section

namespace ConductorDescent.Interval.Last

universe u v

open Boundary Finset Time Strict
open scoped Classical

variable {m : ℕ} {d e : ℂ} {G : Type u} [Fintype G] [Group G] {A B : G → ℂ}

theorem Half.sparse (h : Half A d m) (t : G) (D : Finset ℂ) (few : D.card ≤ 3)
    (omit_one : 1 ∉ D) (cover : ∀ z ∈ products t A, z ^ 143 ≠ 1 → z ^ 143 ∈ D) :
    powerCount 143 d (rowBag A) ≤ powerCount 143 1 (products t A) + 3 * m := by
  have nd := letter_ne_zero (by decide) h.valid
  have limit (z) (hz : z ∈ D) : powerCount 143 (d / z) (rowBag A) ≤ m := by
    apply h.small
    by_cases nz : z = 0
    · rw [nz, div_zero]
      exact Ne.symm nd
    exact div_ne nz (fun e => omit_one (e ▸ hz)) nd
  have point (x : G) : (if A x ^ 143 = d then 1 else 0) ≤
      (if (A x * star (A (x * t))) ^ 143 = 1 then 1 else 0) +
        ∑ z ∈ D, if A (x * t) ^ 143 = d / z then 1 else 0 := by
    by_cases src : A x ^ 143 = d
    · rw [ite_eq_left src]
      let z := (A x * star (A (x * t))) ^ 143
      by_cases back : z = 1
      · rw [ite_eq_left back]
        omega
      rw [ite_eq_right back, zero_add]
      have hit : z ∈ D := cover _ (Multiset.mem_map.mpr ⟨x, mem_univ x, rfl⟩) back
      have nz : z ≠ 0 := pow_ne_zero _
        (letter_ne_zero (by decide) (letter_product_star (h.row x) (h.row (x * t))))
      have dest : A (x * t) ^ 143 = d / z := by
        rw [eq_div_iff nz, mul_comm, ← src]
        exact ((power_eq h.row t x z).mp rfl).symm
      calc
        1 = (if A (x * t) ^ 143 = d / z then 1 else 0) := (ite_eq_left dest).symm
        _ ≤ _ := single_le_sum (f := fun w => if A (x * t) ^ 143 = d / w then 1 else 0)
          (fun _ _ => Nat.zero_le _) hit
    rw [ite_eq_right src]
    exact Nat.zero_le _
  have total := sum_le_sum (s := univ) (fun x _ => point x)
  rw [sum_add_distrib, sum_comm (s := univ) (t := D)] at total
  simp only [shift_count, ← powerCount_row] at total
  have cap := sum_le_card_nsmul D (fun z => powerCount 143 (d / z) (rowBag A)) m limit
  rw [smul_eq_mul] at cap
  exact total.trans (Nat.add_le_add_left (cap.trans (Nat.mul_le_mul_right _ few)) _)

end ConductorDescent.Interval.Last
