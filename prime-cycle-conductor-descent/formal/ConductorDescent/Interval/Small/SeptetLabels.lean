module

import ConductorDescent.Basic.ListIdentities
public import ConductorDescent.Interval.Small.SeptetOverlap
import ConductorDescent.SmallNorm.LagProduct
import ConductorDescent.Interval.AssemblyBags

/-!
# Products of triangle labels
-/

public section

namespace ConductorDescent.Interval.Small.Septet

open Boundary SmallNorm Finset Strict Time Further.Range
open scoped Classical

universe u

variable {k p q r m : ℕ} {G : Type u} [Fintype G] {A B : G → ℂ}
    {X Y : Multiset ℂ} {L : List ℕ} {t : G}
variable {a b c d u v w z : ℂ}


theorem constant (pp : p.Prime) (pm : p ∣ m) (h : z ∈ cycleBag p a) :
    z ^ m = a ^ m := by
  obtain ⟨w, rfl⟩ := pm
  rw [pow_mul, cycle_power pp h, pow_mul]

theorem kill (co : Nat.Coprime q 3) (h : z ^ q = 1) (t : z ^ 3 = 1) : z = 1 :=
  orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_coprimes co
    (orderOf_dvd_of_pow_eq_one h) (orderOf_dvd_of_pow_eq_one t))

theorem two_labels (prod : X.prod = 1) (bound : ∀ z ∈ X, (z ^ m) ^ 5 = 1)
    (eq : X = cycleBag 3 a + cycleBag 3 b + (cycleBag 5 c + cycleBag 5 d)) :
    a ^ m * b ^ m = 1 := by
  subst X
  have both : ∀ x y : ℂ, (x * y) ^ 5 = x ^ 5 * y ^ 5 := fun _ _ => mul_pow ..
  have ha := bound a (by simp [cycle_origin (by decide : Nat.Prime 3)])
  have hb := bound b (by simp [cycle_origin (by decide : Nat.Prime 3)])
  have hc := bound c (by simp [cycle_origin (by decide : Nat.Prime 5)])
  have hd := bound d (by simp [cycle_origin (by decide : Nat.Prime 5)])
  refine kill (by decide : Nat.Coprime 5 3) (by rw [both, ha, hb, one_mul]) ?_
  simp only [Multiset.prod_add, odd_cycle_product (by decide : Odd 3),
    odd_cycle_product (by decide : Odd 5)] at prod
  have h := congrArg (· ^ m) prod
  simp only [mul_pow, one_pow, pow_right_comm c 5, pow_right_comm d 5, hc, hd, mul_one] at h
  rwa [mul_pow, pow_right_comm a, pow_right_comm b]

theorem three_labels (prod : X.prod = 1) (bound : ∀ z ∈ X, (z ^ m) ^ 7 = 1)
    (eq : X = cycleBag 3 a + cycleBag 3 b + (cycleBag 3 c + cycleBag 7 d)) :
    a ^ m * b ^ m * c ^ m = 1 := by
  subst X
  have ha := bound a (by simp [cycle_origin (by decide : Nat.Prime 3)])
  have hb := bound b (by simp [cycle_origin (by decide : Nat.Prime 3)])
  have hc := bound c (by simp [cycle_origin (by decide : Nat.Prime 3)])
  have hd := bound d (by simp [cycle_origin (by decide : Nat.Prime 7)])
  refine kill (by decide : Nat.Coprime 7 3)
    (by rw [mul_pow, mul_pow, ha, hb, hc, one_mul, one_mul]) ?_
  simp only [Multiset.prod_add, odd_cycle_product (by decide : Odd 3),
    odd_cycle_product (by decide : Odd 7)] at prod
  have h := congrArg (· ^ m) prod
  simp only [mul_pow, one_pow, pow_right_comm d 7, hd, mul_one] at h
  rwa [mul_pow, mul_pow, pow_right_comm a, pow_right_comm b, pow_right_comm c]

variable [Group G]

theorem Layer.powers (h : Layer q m A B) (t : G) :
    ∀ z ∈ rowBag (correctedList A B t), (z ^ m) ^ q = 1 := by
  rw [Assembly.corrected]
  intro z hz
  rcases Multiset.mem_add.mp hz with hz | hz
  · rcases Multiset.mem_add.mp hz with hz | hz
    · obtain ⟨x, _, rfl⟩ := Multiset.mem_map.mp hz
      rw [mul_pow, ← star_pow, mul_pow, ← star_pow, h.2.1, h.2.1, star_one, one_mul]
    obtain ⟨x, _, rfl⟩ := Multiset.mem_map.mp hz
    rw [mul_pow, ← star_pow, mul_pow, ← star_pow, h.2.2.1, h.2.2.1, star_one, one_mul]
  have : z = 1 := by simpa using hz
  rw [this, one_pow, one_pow]

end ConductorDescent.Interval.Small.Septet
