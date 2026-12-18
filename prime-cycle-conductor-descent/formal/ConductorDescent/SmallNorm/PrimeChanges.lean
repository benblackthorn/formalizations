module

public import ConductorDescent.SmallNorm.Confined
public import ConductorDescent.SmallNorm.PowerPeriods

/-!
# Changes of label at a shift on a prime group

Every proper label class has a directed edge leaving it at each
nonidentity shift. A single nonidentity ratio would therefore permute
the set of labels. When the alphabet has least prime five and there are
at most three labels, taking their product rules this out.
-/

public section

namespace ConductorDescent.SmallNorm

open Boundary ConductorDescent.Interval Finset

universe u

variable {k m : ℕ} {G : Type u} [Group G] [Fintype G] {A : G → ℂ} {t : G}

theorem full_order (prime : (Fintype.card G).Prime) (ne : t ≠ 1) :
    orderOf t = Fintype.card G :=
  ((Nat.dvd_prime prime).mp orderOf_dvd_card).resolve_left (fun e => ne (orderOf_eq_one_iff.mp e))

omit [Group G] in
theorem row_power_mem (A : G → ℂ) (m : ℕ) (x : G) : A x ^ m ∈ powerImage m (rowBag A) :=
  Multiset.mem_toFinset.mpr (Multiset.mem_map_of_mem _ (Multiset.mem_map_of_mem _ (mem_univ_val _)))

theorem outgoing (prime : (Fintype.card G).Prime) (ne : t ≠ 1)
    (varied : ¬ Confined m A) {z : ℂ} (mem : z ∈ powerImage m (rowBag A)) :
    ∃ x, A x ^ m = z ∧ A (x * t) ^ m ≠ z := by
  let S := univ.filter fun x => A x ^ m = z
  have pos : 0 < S.card := by
    obtain ⟨u, hu, rfl⟩ := Multiset.mem_map.mp (Multiset.mem_toFinset.mp mem)
    obtain ⟨x, _, rfl⟩ := Multiset.mem_map.mp hu
    exact card_pos.mpr ⟨x, mem_filter.mpr ⟨mem_univ _, rfl⟩⟩
  by_contra! all
  have closed (x : G) (hx : x ∈ S) : x * t ∈ S :=
    mem_filter.mpr ⟨mem_univ _, all x (mem_filter.mp hx).2⟩
  have div := stable_card _ closed
  rw [full_order prime ne] at div
  have full : S = univ := eq_of_subset_of_card_le (subset_univ _)
    ((card_univ).trans_le (Nat.le_of_dvd pos div))
  have same (x : G) : A x ^ m = z :=
    (mem_filter.mp (show x ∈ S by rw [full]; exact mem_univ _)).2
  exact varied (fun x y => (same x).trans (same y).symm)

private theorem moves {S : Finset ℂ} {h : ℂ} (good : NontrivialRatio h)
    (few : S.card ≤ 3) (pos : 0 < S.card) (nz : ∀ z ∈ S, z ≠ 0) :
    ¬ S.image (· / h) ⊆ S := by
  intro sub
  have inj : Function.Injective (fun x : ℂ => x / h) :=
    fun _ _ eq => (div_left_inj₀ good.nz).mp eq
  have same := eq_of_subset_of_card_le sub (card_image_of_injective _ inj).ge
  have prod : ∏ z ∈ S, z / h = ∏ z ∈ S, z := by
    rw [← prod_image (f := fun x : ℂ => x) inj.injOn, same]
  have nonzero : (∏ z ∈ S, z) ≠ 0 := prod_ne_zero_iff.mpr nz
  rw [prod_div_distrib, prod_const, div_eq_iff (pow_ne_zero _ good.nz)] at prod
  have eq := mul_left_cancel₀ nonzero ((mul_one _).trans prod)
  rcases (show S.card = 1 ∨ S.card = 2 ∨ S.card = 3 by omega) with e | e | e
  · rw [e, pow_one] at eq
    exact good.ne eq.symm
  · rw [e, pow_two] at eq
    exact good.diff (mul_right_cancel₀ good.nz ((inv_mul_cancel₀ good.nz).trans eq))
  rw [e] at eq
  exact good.cube eq.symm

/-- Two different nonidentity ratios occur at every nonidentity shift. -/
theorem two_changes (hk : 0 < k) (least : 5 = k.minFac) (row : IsRow k A)
    (prime : (Fintype.card G).Prime) (ne : t ≠ 1)
    (few : (powerImage m (rowBag A)).card ≤ 3) (varied : ¬ Confined m A) :
    ∃ z w : ℂ, z ≠ 1 ∧ w ≠ 1 ∧ z ≠ w ∧ 0 < powerCount m z (products t A) ∧
      0 < powerCount m w (products t A) := by
  let S := powerImage m (rowBag A)
  let f := fun x => (A x * star (A (x * t))) ^ m
  have nz (z) (mem : z ∈ S) : z ≠ 0 := by
    obtain ⟨u, hu, rfl⟩ := Multiset.mem_map.mp (Multiset.mem_toFinset.mp mem)
    obtain ⟨x, _, rfl⟩ := Multiset.mem_map.mp hu
    exact pow_ne_zero _ (letter_ne_zero hk.ne' (row x))
  have eq (x : G) : f x = A x ^ m / A (x * t) ^ m := by
    unfold f
    rw [star_eq_inv hk.ne' (row _), ← div_eq_mul_inv, div_pow]
  have good (x : G) (h : A (x * t) ^ m ≠ A x ^ m) : NontrivialRatio (f x) :=
    nontrivial_ratio hk least (letter_pow (letter_product_star (row x) (row _)))
      ((eq x).trans_ne (div_ne_one_of_ne h.symm))
  have counted (x : G) : 0 < powerCount m (f x) (products t A) :=
    Multiset.count_pos.mpr (Multiset.mem_map_of_mem _ (Multiset.mem_map_of_mem _
      (mem_univ_val x)))
  have one := row_power_mem A m 1
  obtain ⟨x, hx, dx⟩ := outgoing prime ne varied one
  have first := good x (hx.symm ▸ dx)
  obtain ⟨u, hu, miss⟩ := not_subset.mp (moves first few (card_pos.mpr ⟨_, one⟩) nz)
  obtain ⟨v, hv, rfl⟩ := mem_image.mp hu
  obtain ⟨y, hy, dy⟩ := outgoing prime ne varied hv
  refine ⟨f x, f y, first.ne, (good y (hy.symm ▸ dy)).ne, ?_, counted x, counted y⟩
  intro same
  rw [same, eq, hy, div_div_cancel₀ (nz v hv)] at miss
  exact miss (row_power_mem A m _)

end ConductorDescent.SmallNorm
