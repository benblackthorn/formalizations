module

public import PSAdaptive
import PSPrefixIndependent

/-! Prefix multiplicity when the suffix can depend on the input. -/

public section
noncomputable section
open Classical
namespace PolynomialSums

/-- The term of index `t` in the expansion of `(1 + 7) ^ (8 * t)` bounds the
number of possible suffixes. -/
private theorem suffix_count_sq_le (t : ℕ) : (8 * t).choose t ^ 2 ≤ 2 ^ (9 * t) := by
  have hterm : 7 ^ (7 * t) * (8 * t).choose t ≤ 8 ^ (8 * t) := by
    change _ ≤ (1 + 7 : ℕ) ^ (8 * t)
    rw [add_pow]
    simpa only [one_pow, one_mul, Nat.cast_id, show 8 * t - t = 7 * t by omega] using
      Finset.single_le_sum (f := fun i => 7 ^ (8 * t - i) * (8 * t).choose i)
        (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (by omega : t < 8 * t + 1))
  have hweight : 2 ^ (39 * t) ≤ (7 ^ (7 * t)) ^ 2 := by
    rw [pow_mul, ← pow_mul 7, show 7 * t * 2 = 14 * t by omega, pow_mul 7]
    exact Nat.pow_le_pow_left (by decide) t
  refine Nat.le_of_mul_le_mul_left ?_ (Nat.pow_pos (by decide : 0 < 2) (n := 39 * t))
  calc
    _ ≤ (7 ^ (7 * t)) ^ 2 * (8 * t).choose t ^ 2 := Nat.mul_le_mul_right _ hweight
    _ = (7 ^ (7 * t) * (8 * t).choose t) ^ 2 := (mul_pow _ _ _).symm
    _ ≤ (8 ^ (8 * t)) ^ 2 := Nat.pow_le_pow_left hterm 2
    _ = 2 ^ (39 * t) * 2 ^ (9 * t) := by
      rw [← pow_add, show (8 : ℕ) = 2 ^ 3 by decide, ← pow_mul, ← pow_mul]
      congr 1
      omega

private theorem prefix_count_le {t : ℕ} (ht : 2 ≤ t) :
    2 * ((8 * t).choose t * ((2 ^ (t / 100)) ^ 6 * 2 ^ (3 * t))) ≤ 2 ^ (8 * t) := by
  apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (Nat.zero_le _)
  rw [mul_pow, mul_pow, mul_pow]
  refine (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (suffix_count_sq_le t))).trans ?_
  simp only [← pow_mul, ← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

private theorem fixed_suffix_count_le {n t : ℕ} {u : V n → F} (hsix : SixShiftBound t u)
    {S T : Finset (Fin n)} (hS : S.card = t) (hST : S ⊆ T) (hT : T.card = 8 * t)
    (a : V n) :
    ((inputCube T a).filter fun x => 32 < (collisionShifts u S x).card).card ≤
      (2 ^ (t / 100)) ^ 6 * 2 ^ (3 * t) := by
  obtain ⟨K, hK, hsub, hbound⟩ := hsix S hS
  let tuples := (Fintype.piFinset fun _ : Fin 6 => K).filter fun z => LinearIndependent F z
  let matchingInputs (z : Fin 6 → V n) := (inputCube T a).filter fun x =>
    ∀ j, z j ∈ collisionShifts u S x
  calc
    _ ≤ (tuples.biUnion matchingInputs).card := by
      apply Finset.card_le_card
      intro x hx
      obtain ⟨hxT, hmany⟩ := Finset.mem_filter.mp hx
      obtain ⟨z, hz, hind⟩ :=
        exists_independent_of_card_gt_pow (h := 6) (collisionShifts u S x) hmany
      have hzK : ∀ j, z j ∈ K := fun j => hsub x (hz j)
      exact Finset.mem_biUnion.mpr ⟨z, Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr hzK, hind⟩,
        Finset.mem_filter.mpr ⟨hxT, hz⟩⟩
    _ ≤ tuples.card * 2 ^ (3 * t) := by
      apply Finset.card_biUnion_le_card_mul
      intro z hz
      obtain ⟨hzK, hind⟩ := Finset.mem_filter.mp hz
      exact hbound T hST hT z (Fintype.mem_piFinset.mp hzK) hind a
    _ ≤ _ := by
      apply Nat.mul_le_mul_right
      refine (Finset.card_filter_le _ _).trans ?_
      rw [Fintype.card_piFinset_const]
      exact Nat.pow_le_pow_left hK 6

/-- Under the six-shift bound for `t ≥ 2`, at most half the inputs in any cube of
`8 * t` free bits have a suffix of `t` of those bits with more than 32 matching prefixes. -/
theorem adaptive_prefix_count : AdaptivePrefixCount := by
  intro n t u ht hsix T hT a
  let bad (S : Finset (Fin n)) := (inputCube T a).filter fun x =>
    32 < (collisionShifts u S x).card
  refine le_trans (Nat.mul_le_mul_left 2 ?_) (prefix_count_le ht)
  calc
    _ ≤ ((T.powersetCard t).biUnion bad).card := by
      apply Finset.card_le_card
      intro x hx
      obtain ⟨hxT, S, hST, hS, hmany⟩ := Finset.mem_filter.mp hx
      exact Finset.mem_biUnion.mpr ⟨S, Finset.mem_powersetCard.mpr ⟨hST, hS⟩,
        Finset.mem_filter.mpr ⟨hxT, hmany⟩⟩
    _ ≤ (T.powersetCard t).card * ((2 ^ (t / 100)) ^ 6 * 2 ^ (3 * t)) := by
      apply Finset.card_biUnion_le_card_mul
      intro S hS
      obtain ⟨hST, hcard⟩ := Finset.mem_powersetCard.mp hS
      exact fixed_suffix_count_le hsix hcard hST hT a
    _ = _ := by rw [Finset.card_powersetCard, hT]

end PolynomialSums
