module

public import PSSelect
import PSSelectProofsCount

/-! Rank hypotheses for long lists in spread sets. -/

public section
noncomputable section
open Classical
namespace PolynomialSums

-- Divide the exponent into m + 1 pieces. One absorbs all the constant factors.
private lemma polynomial_bound (C m N : ℕ) (hN : 0 < N) :
    ∃ K : ℕ, ∀ k : ℕ, K ≤ k → C * k ^ m ≤ 2 ^ (k / N) := by
  let D := N * (m + 1)
  have hD : 0 < D := Nat.mul_pos hN (Nat.succ_pos _)
  refine ⟨C * D ^ m * D, ?_⟩
  intro k hk
  let t := k / D
  have hc : C * D ^ m ≤ t := (Nat.le_div_iff_mul_le hD).mpr hk
  have ht : t + 1 ≤ 2 ^ t := Nat.lt_two_pow_self
  have he : t * (m + 1) ≤ k / N := by
    unfold t D
    rw [← Nat.div_div_eq_div_mul]
    exact Nat.div_mul_le_self _ _
  calc
    _ ≤ C * (D * (t + 1)) ^ m :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.lt_mul_div_succ k hD).le _)
    _ = C * D ^ m * (t + 1) ^ m := by rw [mul_pow, mul_assoc]
    _ ≤ (t + 1) ^ (m + 1) := by
      rw [pow_succ']
      exact Nat.mul_le_mul_right _ (hc.trans (Nat.le_succ _))
    _ ≤ (2 ^ t) ^ (m + 1) := Nat.pow_le_pow_left ht _
    _ ≤ 2 ^ (k / N) := by
      rw [← pow_mul]
      exact Nat.pow_le_pow_right (by decide) he

private lemma list_cost (d c N : ℕ) (hN : 0 < N) :
    ∃ K : ℕ, ∀ a k q : ℕ, K ≤ k → 2 ≤ k → a ≤ k ^ d → q ≤ k ^ (d - 1) →
      3 * (c * (a * q)) ^ 2 * 2 ^ (k - k / N) ≤ 2 ^ (k - 2) := by
  obtain ⟨K, hK⟩ := polynomial_bound (12 * c ^ 2) ((d + (d - 1)) * 2) N hN
  refine ⟨K, ?_⟩
  intro a k q hk hk2 ha hq
  have hlength : c * (a * q) ≤ c * k ^ (d + (d - 1)) := by
    rw [pow_add]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul ha hq)
  have hcost : 2 ^ 2 * (3 * (c * (a * q)) ^ 2) ≤ 2 ^ (k / N) := by
    rw [← mul_assoc]
    refine (Nat.mul_le_mul_left 12 (Nat.pow_le_pow_left hlength 2)).trans ?_
    rw [mul_pow, ← mul_assoc, ← pow_mul]
    exact hK k hk
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 2 ^ 2 by decide)
  rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le hk2]
  refine (Nat.mul_le_mul_right _ hcost).trans ?_
  rw [← pow_add, Nat.add_sub_of_le (Nat.div_le_self _ _)]

/-- For each fixed length multiplier, the spread and block rank estimates yield
many lists with independent evaluations and the same forms for the product test. -/
theorem long_selection_of_ranks (d : ℕ) (hd : 2 ≤ d) (hs : SpreadRank d) (hb : BlockRank d) :
    LongSelection d := by
  obtain ⟨C, K₁, hC, spread⟩ := hs
  obtain ⟨K₂, N, D, _, hN, _, blocks⟩ := hb
  intro c hc
  obtain ⟨K₃, cost⟩ := list_cost d c N hN
  let M := C * c + 400 * D + 1
  have hM : 0 < M := Nat.succ_pos _
  refine ⟨M, max 2 (max K₁ (max K₂ K₃)), hM, le_max_left _ _, ?_⟩
  intro a k q hk hka ha hq hMq S hS hspread
  have hk2 : 2 ≤ k := by omega
  have hL : 1 ≤ c * (a * q) := Nat.mul_pos hc (Nat.mul_pos (by omega) hq)
  have hq' : q ≤ k ^ (d - 1) := (Nat.le_mul_of_pos_left q hM).trans hMq
  obtain ⟨S₀, h, u, A, hsub, hsize, hforms, hdisj, hA, hsupp, hblocks⟩ :=
    blocks a k (by omega) hka ha S hS
  refine ⟨h, u, A, hforms, hdisj, hA, hsupp, ?_⟩
  have hB : 2 * 2 ^ (k - 2) ≤ S₀.card := by
    rw [← pow_succ', show k - 2 + 1 = k - 1 by omega]
    exact hsize
  have heval (T : Finset (V a)) (ht : T ⊆ S₀) (hn : 2 ^ (k - 2) ≤ T.card) :
      c * (a * q) ≤ spanDim (values d '' (T : Set (V a))) := by
    apply Nat.le_of_mul_le_mul_left _ hC
    calc
      C * (c * (a * q)) = a * (C * c * q) := by ac_rfl
      _ ≤ a * (M * q) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by unfold M; omega))
      _ ≤ a * k ^ (d - 1) := Nat.mul_le_mul_left _ hMq
      _ ≤ _ := spread a k (by omega) hka S hspread T (ht.trans hsub) hn
  have hprod (T : Finset (V a)) (ht : T ⊆ S₀) (hn : 2 ^ (k - k / N) ≤ T.card) :
      400 * q < k * spanDim (products u '' (T : Set (V a))) := by
    apply Nat.lt_of_mul_lt_mul_left (a := D)
    calc
      D * (400 * q) = 400 * D * q := by ac_rfl
      _ < M * q := Nat.mul_lt_mul_of_pos_right (by unfold M; omega) hq
      _ ≤ k ^ (d - 1) := hMq
      _ = k * k ^ (d - 2) := by rw [show d - 1 = d - 2 + 1 by omega, pow_succ']
      _ ≤ k * (D * spanDim (products u '' (T : Set (V a)))) :=
        Nat.mul_le_mul_left _ (hblocks T ht hn)
      _ = _ := mul_left_comm _ _ _
  rw [pow_mul]
  refine (full_list_count d hd a k q h _ _ _ hL Nat.one_le_two_pow
    (cost a k q (by omega) hk2 ha hq') S₀ u hB heval hprod).trans ?_
  apply Nat.mul_le_mul_left
  refine Nat.card_le_card_of_injective
    (fun X => ⟨X.val, fun i => hsub (X.property.1 i), X.property.2⟩) ?_
  intro X Y heq
  have hv := congrArg Subtype.val heq
  exact Subtype.ext hv

end PolynomialSums
