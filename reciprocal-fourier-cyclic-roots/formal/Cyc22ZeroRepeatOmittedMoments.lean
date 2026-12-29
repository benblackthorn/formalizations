module

public import Cyc22BandEightConstantColumnsMean

public section

open Legendre.Kary.Signed.C22PrimeNewton renaming F → K

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators Classical
open Legendre.Kary.Signed.C22PrimeNewton (primeFact)

noncomputable section

namespace BandEight.ConstantRows

attribute [local instance] primeFact

/-- A single fixed order-five dilation annihilates all three low power sums. -/
private theorem low_power_on_permuted (S : Finset K) (o : K) (n : ℕ)
    (hn : n = 1 ∨ n = 2 ∨ n = 3)
    (closed : ∀ x ∈ S, o+3*(x-o) ∈ S) :
    (∑ x ∈ S, (x-o)^n) = 0 := by
  let f : K → K := fun x => o+3*(x-o)
  have read (x : K) : f x-o = 3*(x-o) := by dsimp [f]; ring
  have inj : Function.Injective f := by
    intro x y h
    have eq : (3 : K)*(x-o) = 3*(y-o) := by rw [← read, ← read, h]
    have cen := mul_left_cancel₀ (by decide : (3 : K) ≠ 0) eq
    exact (sub_add_cancel x o).symm.trans
      ((congrArg (fun t : K => t+o) cen).trans (sub_add_cancel y o))
  have same : S.image f = S := by
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx
      exact closed u hu
    · exact le_of_eq (Finset.card_image_of_injective _ inj).symm
  let s := ∑ x ∈ S, (x-o)^n
  have fixed : s = (3 : K)^n*s := by
    calc
      s = ∑ x ∈ S.image f, (x-o)^n := by rw [same]
      _ = ∑ x ∈ S, (f x-o)^n := by rw [Finset.sum_image inj.injOn]
      _ = _ := by
        rw [show s = ∑ x ∈ S, (x-o)^n from rfl, Finset.mul_sum]
        exact Finset.sum_congr rfl fun x _ => by rw [read, mul_pow]
  have ne : (3 : K)^n ≠ 1 := by rcases hn with rfl | rfl | rfl <;> decide
  have h : ((3 : K)^n-1)*s = 0 := by rw [sub_mul, one_mul, ← fixed, sub_self]
  exact (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr ne)

/-- For the actual varying column set L=Cᶜ minus the omitted minority
key l, its first three moments about the original column center are -l^n. -/
theorem omitted_raw_power (o eps l : K) (not_C : l ∉ level o eps) (n : ℕ)
    (hn : n = 1 ∨ n = 2 ∨ n = 3) :
    (∑ x ∈ (level o eps)ᶜ.erase l, (x-o)^n) = -(l-o)^n := by
  have all : (∑ x : K, (x-o)^n) = 0 :=
    low_power_on_permuted Finset.univ o n hn (fun _ _ => Finset.mem_univ _)
  have Czero : (∑ x ∈ level o eps, (x-o)^n) = 0 := by
    apply low_power_on_permuted _ o n hn
    intro x hx
    rw [level_iff, show o+3*(x-o)-o = 3*(x-o) by ring,
      mul_pow, show (3 : K)^5 = 1 by decide, one_mul, level_iff.mp hx]
  have complement : (∑ x ∈ (level o eps)ᶜ, (x-o)^n) = 0 := by
    have both : (∑ x ∈ level o eps, (x-o)^n) + ∑ x ∈ (level o eps)ᶜ, (x-o)^n =
        ∑ x : K, (x-o)^n := by
      rw [← Finset.sum_union disjoint_compl_right, Finset.union_compl]
    rw [Czero, zero_add, all] at both
    exact both
  have e : (l-o)^n + ∑ x ∈ (level o eps)ᶜ.erase l, (x-o)^n = 0 := by
    have mem : l ∈ (level o eps)ᶜ := Finset.mem_compl.mpr not_C
    exact (Finset.add_sum_erase _ (fun x => (x-o)^n) mem).trans complement
  linear_combination e

/-- Recenter the same five entries; the second and third moments needed
by the 5×9 determinant expansion are l² and -3l³, not raw -l² and -l³. -/
theorem omitted_centered_powers (o eps l : K)
    (hs : eps = 1 ∨ eps = -1) (not_C : l ∉ level o eps) :
    let L := (level o eps)ᶜ.erase l
    (∑ x ∈ L, ((x-o)+(l-o)/5)^2) = (l-o)^2 ∧
      (∑ x ∈ L, ((x-o)+(l-o)/5)^3) = -3*(l-o)^3 := by
  let L := (level o eps)ᶜ.erase l
  let b := l-o
  let d := b/5
  have sz : L.card = 5 := by
    unfold L
    rw [Finset.card_erase_of_mem (Finset.mem_compl.mpr not_C),
      Finset.card_compl, level_size o hs, ZMod.card]
  have r1 : (∑ x ∈ L, (x-o)) = -b := by
    simpa only [pow_one] using omitted_raw_power o eps l not_C 1 (Or.inl rfl)
  have r2 : (∑ x ∈ L, (x-o)^2) = -b^2 :=
    omitted_raw_power o eps l not_C 2 (Or.inr (Or.inl rfl))
  have r3 : (∑ x ∈ L, (x-o)^3) = -b^3 :=
    omitted_raw_power o eps l not_C 3 (Or.inr (Or.inr rfl))
  have hdiv : (5 : K)⁻¹ = 9 := inv_eq_of_mul_eq_one_right (by decide)
  change (∑ x ∈ L, ((x-o)+d)^2) = b^2 ∧
    (∑ x ∈ L, ((x-o)+d)^3) = -3*b^3
  constructor
  · calc
      _ = (∑ x ∈ L, (x-o)^2) + (2*d)*(∑ x ∈ L, (x-o)) + 5*d^2 := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        rw [show 5*d^2 = ∑ _ ∈ L, d^2 by rw [Finset.sum_const, sz, nsmul_eq_mul,Nat.cast_ofNat],
          ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun _ _ => by ring
      _ = b^2 := by
        unfold d
        rw [r2, r1, div_eq_mul_inv, hdiv]
        have h : (5 : K)*9^2-2*9-1 = 1 := by decide
        linear_combination b^2*h
  · calc
      _ = (∑ x ∈ L, (x-o)^3) + (3*d)*(∑ x ∈ L, (x-o)^2) +
          (3*d^2)*(∑ x ∈ L, (x-o)) + 5*d^3 := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
          ← Finset.sum_add_distrib]
        rw [show 5*d^3 = ∑ _ ∈ L, d^3 by rw [Finset.sum_const, sz, nsmul_eq_mul,Nat.cast_ofNat],
          ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun _ _ => by ring
      _ = -3*b^3 := by
        unfold d
        rw [r3, r2, r1, div_eq_mul_inv, hdiv]
        have h : (5 : K)*9^3-3*9^2-3*9-1 = -3 := by decide
        linear_combination b^3*h

end BandEight.ConstantRows

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
