module

public import PSCodeData

/-! Monomial counts and the growth of quadratic evaluation rank. -/

public section
noncomputable section
open Classical
namespace PolynomialSums

private theorem weighted_term_count (k s : ℕ) :
    Fintype.card (Term k s) * 7 ^ (k - s) ≤ 8 ^ k := by
  let small := Finset.univ.filter fun S : Finset (Fin k) => S.card ≤ s
  calc
    _ = ∑ _S ∈ small, 7 ^ (k - s) := by
      rw [Finset.sum_const, smul_eq_mul, Fintype.card_subtype]
    _ ≤ ∑ S ∈ small, 7 ^ (k - S.card) := by
      refine Finset.sum_le_sum fun S hS => Nat.pow_le_pow_right (by decide) ?_
      exact Nat.sub_le_sub_left (Finset.mem_filter.mp hS).2 k
    _ ≤ ∑ S : Finset (Fin k), 7 ^ (k - S.card) :=
      Finset.sum_le_sum_of_subset (Finset.subset_univ small)
    _ = 8 ^ k := by
      simpa only [one_pow, one_mul, Fintype.card_fin] using
        Fintype.sum_pow_mul_eq_add_pow (Fin k) (1 : ℕ) 7

private theorem term_count_cubed {k t : ℕ} (ht : 3 * t ≤ k) :
    Fintype.card (Term k (3 * t)) ^ 3 ≤ 2 ^ (k + 24 * t) := by
  let N := Fintype.card (Term k (3 * t))
  refine Nat.le_of_mul_le_mul_right (c := 2 ^ (8 * (k - 3 * t))) ?_ (Nat.pow_pos (by decide))
  calc
    N ^ 3 * 2 ^ (8 * (k - 3 * t)) ≤ N ^ 3 * (7 ^ 3) ^ (k - 3 * t) := by
      rw [Nat.pow_mul]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) _)
    _ = (N * 7 ^ (k - 3 * t)) ^ 3 := by
      rw [Nat.mul_pow, ← Nat.pow_mul, Nat.mul_comm 3, Nat.pow_mul]
    _ ≤ (8 ^ k) ^ 3 := Nat.pow_le_pow_left (weighted_term_count k (3 * t)) _
    _ = 2 ^ (k + 24 * t) * 2 ^ (8 * (k - 3 * t)) := by
      rw [show (8 : ℕ) = 2 ^ 3 by rfl, ← Nat.pow_mul, ← Nat.pow_mul, ← Nat.pow_add]
      congr 1
      omega

private theorem fixed_power_bound {k t d : ℕ} (hd : 2 ≤ d) (hk : k ≤ 600 * t)
    (ht : 600 * (2 * d) * (2 * d) ≤ t) : k ^ d ≤ 2 ^ t := by
  let x := t / (2 * d)
  have hx : 600 * (2 * d) ≤ x := (Nat.le_div_iff_mul_le (by omega)).mpr ht
  have hxpow : x + 1 ≤ 2 ^ x := Nat.lt_two_pow_self
  have hbase : k ≤ (2 ^ x) ^ 2 := by
    calc
      k ≤ 600 * t := hk
      _ ≤ 600 * (2 * d * (x + 1)) :=
        Nat.mul_le_mul_left _ (Nat.lt_mul_div_succ t (by omega)).le
      _ = 600 * (2 * d) * (x + 1) := (Nat.mul_assoc _ _ _).symm
      _ ≤ 2 ^ x * 2 ^ x := Nat.mul_le_mul (hx.trans Nat.lt_two_pow_self.le) hxpow
      _ = (2 ^ x) ^ 2 := (pow_two _).symm
  refine (Nat.pow_le_pow_left hbase d).trans ?_
  rw [← Nat.pow_mul, ← Nat.pow_mul]
  exact Nat.pow_le_pow_right (by decide) (Nat.div_mul_le_self t (2 * d))

private theorem dependence_bound {k t d : ℕ} (ht : 0 < t) (hk : 300 * t ≤ k)
    (hpow : k ^ d ≤ 2 ^ t) :
    2 * (k ^ d * Fintype.card (Term k (3 * t)) + 1) ^ 2 < 2 ^ k := by
  let N := Fintype.card (Term k (3 * t))
  have hN : 1 ≤ N := Fintype.card_pos_iff.mpr ⟨⟨∅, by simp⟩⟩
  have hbase : k ^ d * N + 1 ≤ 2 ^ (t + 1) * N := by
    have hlarge : 1 ≤ 2 ^ t * N := Nat.mul_pos Nat.one_le_two_pow hN
    rw [Nat.pow_succ, Nat.mul_comm _ 2, Nat.mul_assoc, two_mul]
    exact Nat.add_le_add (Nat.mul_le_mul_right N hpow) hlarge
  have hcubed : (k ^ d * N + 1) ^ 3 ≤ 2 ^ ((t + 1) * 3 + (k + 24 * t)) := by
    refine (Nat.pow_le_pow_left hbase 3).trans ?_
    rw [Nat.mul_pow, ← Nat.pow_mul, Nat.pow_add]
    exact Nat.mul_le_mul_left _ (term_count_cubed (by omega))
  apply lt_of_pow_lt_pow_left₀ 3 (Nat.zero_le _)
  calc
    (2 * (k ^ d * N + 1) ^ 2) ^ 3 = 2 ^ 3 * ((k ^ d * N + 1) ^ 3) ^ 2 := by
      rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul]
    _ ≤ 2 ^ 3 * (2 ^ ((t + 1) * 3 + (k + 24 * t))) ^ 2 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hcubed _)
    _ < (2 ^ k) ^ 3 := by
      rw [← Nat.pow_mul, ← Nat.pow_mul, ← Nat.pow_add]
      exact Nat.pow_lt_pow_right (by decide) (by omega)

/-- At degree three times the scale, the monomials leave room for a dependence,
and the scale is large enough for the deletion bound. -/
theorem code_scale : ∀ d : ℕ, 2 ≤ d → CodeScale d := by
  intro d hd
  let l := d + 1
  let K := 300 * (l + 600 * (2 * d) * (2 * d) + 600 ^ d * l ^ l)
  refine ⟨K, by omega, ?_⟩
  intro k hk
  let t := k / 300
  have hl : l ≤ t := by omega
  have ht : 0 < t := by omega
  have hratio : k ≤ 600 * t := by omega
  have hpow := fixed_power_bound hd hratio (by omega)
  refine ⟨hl, dependence_bound ht (by omega) hpow, ?_⟩
  calc
    k ^ d * l ^ l ≤ (600 * t) ^ d * l ^ l :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hratio _)
    _ = t ^ d * (600 ^ d * l ^ l) := by
      rw [Nat.mul_pow, Nat.mul_comm (600 ^ d), Nat.mul_assoc]
    _ < t ^ d * t := Nat.mul_lt_mul_of_pos_left (by omega) (Nat.pow_pos ht)
    _ = t ^ l := (Nat.pow_succ _ _).symm

/-- The one-element deletions of the pivot sets give a linear gain in quadratic rank. -/
theorem code_growth_of_moments :
    CodeMoments → CodePivots → CodeShadow → (∀ d : ℕ, 2 ≤ d → CodeGrowth d) := by
  intro moments pivots shadow d hd
  obtain ⟨K, hK, hscale⟩ := code_scale d hd
  let l := d + 1
  refine ⟨600 * l, K, by omega, hK, ?_⟩
  intro a k hk ha A hA
  let t := k / 300
  obtain ⟨hl, hdep, hsize⟩ := hscale k hk
  have hsmall : 2 * (a * Fintype.card (Term k (3 * t)) + 1) ^ 2 < 2 ^ k := by
    refine lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ?_ _)) hdep
    exact Nat.add_le_add_right (Nat.mul_le_mul_right _ ha) _
  obtain ⟨T, P, hT, hpos, hinj, hzero⟩ := moments a k (3 * t) hsmall A hA
  obtain ⟨B, hcard, hlarge, hfaces⟩ := pivots a k (3 * t) T P hinj hzero
  have hrank : B.card ≤ a := by
    rw [hcard]
    simpa only [spanDim, V, Module.finrank_pi, Fintype.card_fin] using
      (Submodule.span F (T : Set (V a))).finrank_le
  have hB : B.card * l ^ l < t ^ l :=
    lt_of_le_of_lt (Nat.mul_le_mul_right _ (hrank.trans ha)) hsize
  have hshadow := shadow k t l (by omega) hl B hB hlarge
  have gain : spanDim (T : Set (V a)) * k ≤
      600 * l * spanDim (values 2 '' (T : Set (V a))) := by
    calc
      spanDim (T : Set (V a)) * k ≤ B.card * (600 * t) := by
        rw [hcard]
        exact Nat.mul_le_mul_left _ (by omega)
      _ = 600 * (B.card * t) := by rw [Nat.mul_left_comm]
      _ ≤ 600 * (l * spanDim (values 2 '' (T : Set (V a)))) :=
        Nat.mul_le_mul_left _ (hshadow.trans (Nat.mul_le_mul_left l hfaces))
      _ = 600 * l * spanDim (values 2 '' (T : Set (V a))) := (Nat.mul_assoc _ _ _).symm
  exact ⟨T, hT, hpos, gain⟩

end PolynomialSums
