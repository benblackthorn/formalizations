module

public import ConductorDescent.Interval.Small.FiveRows
public import ConductorDescent.Interval.Small.Cancellation
public import ConductorDescent.SmallNorm.PowerPeriods

/-!
# Periods and the number of agreements over all shifts
-/

public section

namespace ConductorDescent.Interval.Small

open Boundary SmallNorm Finset Strict Time
open scoped Classical Pointwise

universe u

variable {k p q r m : ℕ} {G : Type u} [Fintype G] {A B : G → ℂ}
    {X Y : Multiset ℂ} {L : List ℕ}

namespace SingleShift

variable [Group G]

private def stabilizer (B : G → ℂ) (m : ℕ) : Subgroup G where
  carrier := {t | ∀ x : G, B (x * t) ^ m = B x ^ m}
  one_mem' := by simp
  mul_mem' := by
    intro a b ha hb x
    rw [← mul_assoc, hb, ha]
  inv_mem' := by
    intro a ha x
    simpa using (ha (x * a⁻¹)).symm

private theorem mass_dvd (B : G → ℂ) (m : ℕ) :
    Nat.card (stabilizer B m) ∣ powerCount m 1 (rowBag B) := by
  let S := univ.filter fun x => B x ^ m = 1
  have eq : (S : Set G) * (stabilizer B m : Set G) = S := by
    ext x
    constructor
    · rintro ⟨y, hy, a, ha, rfl⟩
      exact mem_filter.mpr ⟨mem_univ _, (ha y).trans (mem_filter.mp hy).2⟩
    · intro hx
      exact ⟨x, hx, 1, (stabilizer B m).one_mem, mul_one x⟩
  have h := (stabilizer B m).card_mul_eq_card_subgroup_mul_card_quotient (S : Set G)
  have card : Nat.card (S : Set G) = S.card := by
    rw [Nat.card_eq_fintype_card]
    exact Fintype.card_coe _
  rw [eq, card] at h
  rw [power_sites]
  exact ⟨_, h⟩

private theorem full_iff (hk : 0 < k) (row : IsRow k B) (t : G) (m : ℕ) :
    powerCount m 1 (products t B) = Fintype.card G ↔ t ∈ stabilizer B m := by
  rw [power_matches hk row, ← card_univ, card_filter_eq_iff]
  exact ⟨fun h x => (h x (mem_univ _)).symm, fun h x _ => (h x).symm⟩

theorem moved_total {d : ℕ} (hk : 0 < k) (row : IsRow k B)
    (move : ∀ t : G, t ≠ 1 → powerCount m 1 (products t B) = Fintype.card G ∨
      powerCount m 1 (products t B) + d = Fintype.card G) :
    ∃ s : ℕ, 0 < s ∧ s ∣ Fintype.card G ∧ s ∣ powerCount m 1 (rowBag B) ∧
      links m 1 (rowBag B) (rowBag B) + d * Fintype.card G =
        Fintype.card G * Fintype.card G + d * s := by
  let S := stabilizer B m
  have dv := S.card_subgroup_dvd_card
  rw [Nat.card_eq_fintype_card (α := G)] at dv
  refine ⟨Nat.card S, Nat.card_pos, dv, mass_dvd B m, ?_⟩
  have local_eq (t : G) : powerCount m 1 (products t B) + d =
      Fintype.card G + if t ∈ S then d else 0 := by
    split
    · rename_i ht
      rw [(full_iff hk row t m).mpr ht]
    · rename_i ht
      rw [add_zero]
      exact (move t (fun eq => ht (eq.symm ▸ S.one_mem))).resolve_left
        fun same => ht ((full_iff hk row t m).mp same)
  have sum := sum_congr (s₁ := univ) rfl fun t _ => local_eq t
  rw [sum_add_distrib, links_total hk row one_ne_zero, sum_add_distrib,
    sum_const, sum_const, card_univ, smul_eq_mul, smul_eq_mul, mul_comm _ d] at sum
  have count : (∑ t : G, if t ∈ S then d else 0) = d * Nat.card S := by
    rw [← sum_filter, sum_const, smul_eq_mul, mul_comm]
    congr 1
    rw [Nat.card_eq_fintype_card]
    exact (Fintype.card_subtype (fun t => t ∈ S)).symm
  rwa [count] at sum


end SingleShift

end ConductorDescent.Interval.Small
