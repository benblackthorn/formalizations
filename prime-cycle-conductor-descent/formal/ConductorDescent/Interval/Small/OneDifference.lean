module

public import ConductorDescent.Interval.Small.Moving
import ConductorDescent.SmallNorm.PrimeChanges

/-!
# At least p labels when the only nonidentity ratio at a lag has order p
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

private theorem next_site (f : G → ℂ) (x t : G) (move : f x ≠ f (x * t)) :
    ∃ y, f y = f (x * t) ∧ f y ≠ f (y * t) := by
  by_contra! stuck
  let S := univ.filter fun y => f y = f (x * t)
  have keep : S.image (· * t) ⊆ S := by
    intro y hy
    obtain ⟨z, hz, rfl⟩ := mem_image.mp hy
    have e := (mem_filter.mp hz).2
    exact mem_filter.mpr ⟨mem_univ _, (stuck z e).symm.trans e⟩
  have eq := eq_of_subset_of_card_le keep
    (by rw [card_image_of_injective _ (mul_left_injective t)])
  have mem : x * t ∈ S.image (· * t) := eq.symm ▸ (mem_filter.mpr ⟨mem_univ _, rfl⟩ : x * t ∈ S)
  obtain ⟨z, hz, e⟩ := mem_image.mp mem
  exact move ((mul_right_cancel e : z = x) ▸ (mem_filter.mp hz).2)

theorem one_difference {t : G} {a : ℂ} (hk : 0 < k) (row : IsRow k B)
    (pp : p.Prime) (ap : a ^ p = 1) (short : (powerImage m (rowBag B)).card < p)
    (only : ∀ z ∈ products t B, z ^ m = 1 ∨ z ^ m = a) :
    powerCount m 1 (products t B) = Fintype.card G := by
  rw [power_matches hk row, ← card_univ, card_filter_eq_iff]
  intro x _
  by_contra move
  let f := fun y => B y ^ m
  have nz (y) : f y ≠ 0 := pow_ne_zero _ (letter_ne_zero hk.ne' (row y))
  have step (y) (ne : f y ≠ f (y * t)) : f y = a * f (y * t) := by
    have h := only (B y * star (B (y * t)))
      (Multiset.mem_map_of_mem _ (mem_univ_val y))
    rw [star_eq_inv hk.ne' (row _), ← div_eq_mul_inv, div_pow,
      div_eq_one_iff_eq (nz (y * t)), div_eq_iff (nz (y * t))] at h
    exact h.resolve_left ne
  have order : orderOf a = p := by
    apply ((Nat.dvd_prime pp).mp (orderOf_dvd_of_pow_eq_one ap)).resolve_left
    intro h
    have e := step x move
    rw [orderOf_eq_one_iff.mp h, one_mul] at e
    exact move e
  have prim : IsPrimitiveRoot a p := by
    rw [← order]
    exact IsPrimitiveRoot.orderOf a
  have orbit (i : ℕ) : ∃ y, f x = a ^ i * f y ∧ f y ≠ f (y * t) := by
    induction i with
    | zero => exact ⟨x, by simp, move⟩
    | succ i ih =>
      obtain ⟨y, e, hit⟩ := ih
      obtain ⟨z, eq, ne⟩ := next_site f y t hit
      exact ⟨z, by rw [pow_succ, mul_assoc, eq, ← step y hit, ← e], ne⟩
  have all (i : Fin p) : ∃ y : ↥(powerImage m (rowBag B)), f x = a ^ i.val * y.val := by
    obtain ⟨y, eq, _⟩ := orbit i.val
    exact ⟨⟨f y, row_power_mem _ _ _⟩, eq⟩
  choose y eq using all
  have ynz (i : Fin p) : (y i).val ≠ 0 :=
    fun h => nz x (by rw [eq i, h, mul_zero])
  have inj : Function.Injective y := by
    intro i j e
    have same := (eq i).symm.trans (eq j)
    rw [e] at same
    exact Fin.ext (prim.pow_inj i.isLt j.isLt (mul_right_cancel₀ (ynz j) same))
  have lower := Fintype.card_le_of_injective _ inj
  rw [Fintype.card_fin, Fintype.card_coe] at lower
  exact (not_lt_of_ge lower) short


end SingleShift

end ConductorDescent.Interval.Small
