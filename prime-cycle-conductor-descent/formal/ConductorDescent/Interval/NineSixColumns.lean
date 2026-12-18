module

public import ConductorDescent.Interval.NineSixProfiles
public import ConductorDescent.Interval.NineDensity
import ConductorDescent.Interval.NineSupport
import ConductorDescent.Interval.NineReflected

/-!
# The occupancy constraints on a marked pair

At most twelve hits can occur at any lag, so the pooled
count is zero or seven. Excess population in a rectangle
forces seven at all nine lags above the quotient point.
-/

public section

namespace ConductorDescent.Interval.Nine

universe u v

open Boundary Finset
open scoped Classical

variable {G : Type u} [Group G] [Fintype G] {π : G →* Three}
    {S T U V : Finset G}

theorem minimumSix (n : Fintype.card G = 27) (onto : Function.Surjective π)
    {w : G → ℕ} (low : ∀ t, cuts S T t ≤ w t) (dv : ∀ t, 7 ∣ w t) (h : Fin 3) :
    7 * minSix (read π S T h) ≤ ∑ t with π t = Multiplicative.ofAdd h, w t := by
  rw [minSix, mul_max_of_nonneg _ _ (Nat.zero_le _)]
  apply max_le (read_support n π low dv h)
  split
  next more =>
    have eq : 7 * 9 = ∑ _t : G with π _t = Multiplicative.ofAdd h, (7 : ℕ) := by
      rw [sum_const, smul_eq_mul, size n onto, mul_comm]
    rw [eq]
    refine sum_le_sum fun t ht => Nat.le_of_dvd ?_ (dv _)
    exact lt_of_lt_of_le (by have := read_excess n onto S T h t (mem_filter.mp ht).2
                             omega) (low _)
  simp

theorem columnSix (n : Fintype.card G = 27) (onto : Function.Surjective π)
    (dv : ∀ t, 7 ∣ cuts S T t + cuts U V t)
    (cap : ∀ t, cuts S T t + cuts U V t < 14) (h : Fin 3) :
    paired (read π S T h) (read π U V h) := by
  let w := fun t => cuts S T t + cuts U V t
  have mass : (∑ t with π t = Multiplicative.ofAdd h, w t) =
      (read π S T h).1 + (read π U V h).1 := by
    unfold w
    rw [sum_add_distrib, read_mass, read_mass]
  have mult : 7 ∣ (read π S T h).1 + (read π U V h).1 :=
    mass ▸ dvd_sum (fun t _ => dv t)
  have l := (minimumSix n onto (fun t => Nat.le_add_right (cuts S T t) _) dv h).trans_eq mass
  have r := (minimumSix n onto (fun t => Nat.le_add_left (cuts U V t) _) dv h).trans_eq mass
  have hi : (read π S T h).1 + (read π U V h).1 ≤ 63 := by
    rw [← mass]
    have bound (t) (_ : t ∈ univ.filter fun t => π t = Multiplicative.ofAdd h) :
        w t ≤ 7 := by unfold w; have := dv t; have := cap t; omega
    refine (sum_le_sum bound).trans ?_
    rw [sum_const, smul_eq_mul, size n onto]
  simp only [paired, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨⟨⟨⟨Nat.mod_eq_zero_of_dvd mult, l⟩, r⟩, hi⟩, no_twenty_eight n π h dv cap⟩

end ConductorDescent.Interval.Nine
