module

public import ConductorDescent.Interval.Incidence

/-!
# An integral count with no nontrivial period

The group of right periods divides every level-set size, hence it
also divides the sum. This applies to pooled directed counts with
possible value twice the prime.
-/

public section

namespace ConductorDescent.Interval.Atom

universe u

open Boundary Finset
open scoped Classical Pointwise

variable {G : Type u} [Group G] (h : G → ℕ)

private def group (h : G → ℕ) : Subgroup G where
  carrier := {s | ∀ t, h (t * s) = h t}
  one_mem' := by simp
  mul_mem' := by
    intro a b u v t
    rw [← mul_assoc, v, u]
  inv_mem' := by
    intro a u t
    simpa using (u (t * a⁻¹)).symm

variable [Fintype G]

private theorem level (j : ℕ) :
    Nat.card (group h) ∣ (univ.filter fun t => h t = j).card := by
  let S := univ.filter fun t => h t = j
  have eq : (S : Set G) * (group h : Set G) = S := by
    ext x
    constructor
    · rintro ⟨t, ht, d, hd, rfl⟩
      exact mem_filter.mpr ⟨mem_univ _, (hd t).trans (mem_filter.mp ht).2⟩
    · intro hx
      exact ⟨x, hx, 1, (group h).one_mem, mul_one x⟩
  have m := (group h).card_mul_eq_card_subgroup_mul_card_quotient (S : Set G)
  have size : Nat.card (S : Set G) = S.card := by
    rw [Nat.card_eq_fintype_card]
    exact Fintype.card_coe _
  rw [eq, size] at m
  exact ⟨_, m⟩

theorem period_one (cop : (∑ t, h t).Coprime (Fintype.card G)) {d : G}
    (eq : ∀ t, h (t * d) = h t) : d = 1 := by
  have sum : Nat.card (group h) ∣ ∑ t, h t := by
    rw [← sum_fiberwise_of_maps_to (fun t ht => mem_image_of_mem h ht) h]
    apply dvd_sum
    intro j _
    rw [sum_congr rfl (fun t ht => (mem_filter.mp ht).2), sum_const, smul_eq_mul]
    exact dvd_mul_of_dvd_left (level h j) _
  have size := (group h).card_subgroup_dvd_card
  rw [Nat.card_eq_fintype_card (α := G)] at size
  have one := Nat.eq_one_of_dvd_coprimes cop sum size
  have sub : Subsingleton (group h) := (Nat.card_eq_one_iff_unique.mp one).1
  exact congrArg Subtype.val (sub.elim (⟨d, eq⟩ : group h) 1)

end ConductorDescent.Interval.Atom
