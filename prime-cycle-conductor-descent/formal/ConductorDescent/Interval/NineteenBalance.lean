module

public import ConductorDescent.Interval.NineteenRows
public import ConductorDescent.SmallNorm.PowerMultiplicity

/-!
# Seventh powers in a completed pentagon row

Each group of five seventh powers is uniform over its fifth
roots. Removing the completion contributes four to the weighted
difference of agreement counts, regardless of the phases.
-/

public section

namespace ConductorDescent.Interval.Nineteen

open Boundary Finset SmallNorm Strict Time
open scoped Classical

universe u

variable {k p q r s m : ℕ} {G : Type u} [Fintype G] [Group G] {A B : G → ℂ}
  {X Y : Multiset ℂ}
  {L : List ℕ} {t : G} {z w : ℂ} {D S T U : Finset ℂ}

theorem balanced (hk : 0 < k) (pack : Packing k X L) (five : ∀ p ∈ L, p = 5)
    (z : ℂ) : 5 * powerCount 7 z X = powerCount 35 (z ^ 5) X := by
  induction pack with
  | nil => simp [powerCount]
  | @cons p a X L pp pd ha tail ih =>
    obtain rfl := five p (by simp)
    rw [powerCount_add,powerCount_add,mul_add,ih (fun p h => five p (List.mem_cons_of_mem _ h)),
      count_coprime hk ha pp (by decide),count_full pp (by decide),← pow_mul]
    change 5 * (if z ^ 5 = a ^ 35 then 1 else 0) + _ = (if a ^ 35 = z ^ 5 then 5 else 0) + _
    by_cases eq : z ^ 5 = a ^ 35
    · rw [ite_eq_left eq, ite_eq_left eq.symm, mul_one]
    rw [ite_eq_right eq, ite_eq_right (Ne.symm eq), mul_zero]

omit [Group G] in
theorem Pentagons.weight (h : Pentagons k A) (hk : 0 < k) :
    5 * agreements 7 (rowBag A) = agreements 35 (rowBag A) + 4 := by
  have at_power (z : ℂ) :
      5 * (powerCount 7 (z ^ 7) (rowBag A) + if 1 = z ^ 7 then 1 else 0) =
        powerCount 35 (z ^ 35) (rowBag A) + if 1 = z ^ 35 then 1 else 0 := by
    have eq := balanced hk h.pack (by simp) (z ^ 7)
    rw [← pow_mul] at eq
    have extra (m) :
        powerCount m (z ^ m) (rowBag (completedRow A)) =
          powerCount m (z ^ m) (rowBag A) + if 1 = z ^ m then 1 else 0 := by
      rw [powerCount_row,Fintype.sum_option, powerCount_row, add_comm]
      simp only [completedRow,Option.elim_none,Option.elim_some,one_pow]
      rfl
    rw [extra,extra] at eq
    exact eq
  have base := at_power 1
  simp only [one_pow, ite_true] at base
  have sum := sum_congr (s₁ := univ) rfl (fun x _ => at_power (A x))
  simp only [eq_comm (a := (1 : ℂ)), ← mul_sum, sum_add_distrib, ← powerCount_row] at sum
  have row (m) : agreements m (rowBag A) = ∑ x, powerCount m (A x ^ m) (rowBag A) := by
    rw [agreements,rowBag,Multiset.map_map]
    rfl
  rw [row,row]
  omega

end ConductorDescent.Interval.Nineteen
