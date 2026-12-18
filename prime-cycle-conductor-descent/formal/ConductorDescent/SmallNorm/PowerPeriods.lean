module

public import ConductorDescent.Interval.LagCounts

/-!
# Periods and agreements of powered rows

When all agreements at a shift come from one label, attaining its
multiplicity forces a period of that label class. The order of the
shift then divides the multiplicity.
-/

public section

namespace ConductorDescent.SmallNorm

open Boundary ConductorDescent.Interval Finset

universe u

variable {k m : ℕ} {G : Type u} [Group G] [Fintype G] {A : G → ℂ} {c : ℂ} {t : G}

/-- A set stable under right multiplication is a union of full orbits. -/
theorem stable_card (S : Finset G) (closed : ∀ x ∈ S, x * t ∈ S) : orderOf t ∣ S.card := by
  classical
  induction S using Finset.strongInductionOn with
  | _ S lower =>
    rcases S.eq_empty_or_nonempty with empty | ⟨x, hx⟩
    · simp [empty]
    let T := (range (orderOf t)).image (fun i => x * t ^ i)
    have size : T.card = orderOf t := by
      unfold T
      rw [card_image_of_injOn, card_range]
      exact fun i hi j hj eq => pow_injOn_Iio_orderOf (mem_range.mp hi) (mem_range.mp hj)
        (mul_left_cancel eq)
    have nonempty := card_pos.mp (size.symm ▸ orderOf_pos t : 0 < T.card)
    have powers (i : ℕ) : x * t ^ i ∈ S := by
      induction i with
      | zero => simpa using hx
      | succ i ih => rw [pow_succ, ← mul_assoc]; exact closed _ ih
    have sub : T ⊆ S := by
      intro y hy
      obtain ⟨i, _, rfl⟩ := mem_image.mp hy
      exact powers i
    have same : T.image (· * t) = T := by
      apply eq_of_subset_of_card_le _ (by
        rw [card_image_of_injective _ (mul_left_injective t)])
      intro y hy
      obtain ⟨z, hz, rfl⟩ := mem_image.mp hy
      obtain ⟨i, _, rfl⟩ := mem_image.mp hz
      exact mem_image.mpr ⟨(i + 1) % orderOf t, mem_range.mpr (Nat.mod_lt _ (orderOf_pos t)),
        by rw [pow_mod_orderOf, pow_succ, mul_assoc]⟩
    have smaller := lower (S \ T) (sdiff_ssubset sub nonempty) (by
      intro y hy
      obtain ⟨inside, outside⟩ := mem_sdiff.mp hy
      refine mem_sdiff.mpr ⟨closed y inside, ?_⟩
      intro hz
      rw [← same] at hz
      obtain ⟨z, h, eq⟩ := mem_image.mp hz
      exact outside ((mul_right_cancel eq) ▸ h))
    have sum := dvd_add smaller (dvd_of_eq size.symm)
    rwa [card_sdiff_of_subset sub, Nat.sub_add_cancel (card_le_card sub)] at sum

omit [Group G] in
theorem power_sites (m : ℕ) (c : ℂ) (A : G → ℂ) :
    powerCount m c (rowBag A) = (univ.filter fun x => A x ^ m = c).card := by
  rw [powerCount_row, card_filter]

theorem power_matches (hk : 0 < k) (row : IsRow k A) (m : ℕ) (t : G) :
    powerCount m 1 (products t A) =
      (univ.filter fun x => A x ^ m = A (x * t) ^ m).card := by
  rw [products, powerCount_row, card_filter]
  apply sum_congr rfl
  intro x _
  rw [star_eq_inv hk.ne' (row _), ← div_eq_mul_inv, div_pow]
  simp only [div_eq_one_iff_eq (pow_ne_zero m (letter_ne_zero hk.ne' (row (x * t))))]

theorem full_matches (hk : 0 < k) (row : IsRow k A)
    (full : Fintype.card G ≤ powerCount m 1 (products t A)) :
    ∀ x, A x ^ m = A (x * t) ^ m := by
  rw [power_matches hk row, ← card_univ] at full
  exact fun x => card_filter_eq_iff.mp (le_antisymm (card_filter_le _ _) full) x (mem_univ _)

theorem period_label (all : ∀ x, A x ^ m = A (x * t) ^ m) (c : ℂ) :
    orderOf t ∣ powerCount m c (rowBag A) := by
  rw [power_sites]
  exact stable_card _ fun x hx => mem_filter.mpr ⟨mem_univ _,
    (all x).symm.trans (mem_filter.mp hx).2⟩

/-- When the other labels occur only once, all agreements at a
nonidentity shift have the specified label. -/
theorem dominant_label (hk : 0 < k) (row : IsRow k A) (ne : t ≠ 1)
    (single : ∀ z : ℂ, z ≠ c → powerCount m z (rowBag A) ≤ 1) :
    powerCount m 1 (products t A) ≤ powerCount m c (rowBag A) ∧
      (powerCount m 1 (products t A) = powerCount m c (rowBag A) →
        orderOf t ∣ powerCount m c (rowBag A)) := by
  let P := univ.filter fun x => A x ^ m = A (x * t) ^ m
  let C := univ.filter fun x => A x ^ m = c
  have sub : P ⊆ C := by
    intro x hx
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    by_contra other
    have one := single _ other
    rw [power_sites] at one
    have eq := card_le_one.mp one x (mem_filter.mpr ⟨mem_univ _, rfl⟩)
      (x * t) (mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2.symm⟩)
    exact ne (mul_left_cancel (eq.symm.trans (mul_one _).symm))
  rw [power_matches hk row, power_sites]
  refine ⟨card_le_card sub, fun eq => stable_card C ?_⟩
  intro x hx
  have mem : x ∈ P := (eq_of_subset_of_card_le sub eq.ge).symm ▸ hx
  exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp mem).2.symm.trans (mem_filter.mp hx).2⟩

end ConductorDescent.SmallNorm
