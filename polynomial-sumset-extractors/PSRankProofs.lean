module

public import PSBlocks
import Mathlib.Algebra.Field.ZMod

/-! Evaluation ranks from repeated cuts, starting with constant or linear monomials. -/

public section
noncomputable section
open Classical
namespace PolynomialSums

private theorem one_le_evaluation_rank {a : ℕ} (j : ℕ) {T : Finset (V a)} (hT : T.Nonempty) :
    1 ≤ spanDim (values j '' (T : Set (V a))) := by
  obtain ⟨x, hx⟩ := hT
  have hne : values j x ≠ 0 := by
    intro hz
    have hempty := congrFun hz (⟨∅, by simp⟩ : Term a j)
    simp [values, mon] at hempty
  rw [← finrank_span_singleton (K := F) hne]
  exact Submodule.finrank_mono (Submodule.span_mono
    (Set.singleton_subset_iff.mpr ⟨x, hx, rfl⟩))

private theorem spanDim_le_linear_evaluation_rank {a : ℕ} (T : Set (V a)) :
    spanDim T ≤ spanDim (values 1 '' T) := by
  let coord : Coeff a 1 →ₗ[F] V a := LinearMap.funLeft F F fun i => ⟨{i}, by simp⟩
  have hcoord : coord ∘ values 1 = id := by
    funext x i
    simp [coord, values, mon]
  have h := Submodule.finrank_map_le coord (Submodule.span F (values 1 '' T))
  rw [Submodule.map_span, ← Set.image_comp, hcoord, Set.image_id] at h
  exact h

/-- The cuts cost at most `k / 5` bits, so the base rank bound applies to each remaining set. -/
private theorem rank_from_large_subsets (hc : EvaluationCuts) {a d e j k b : ℕ}
    (hd : 1 ≤ d) (hdeg : e + j = d) (hk : 10 * d ≤ k) {T : Finset (V a)}
    (hT : 2 ^ (k - 2) ≤ T.card)
    (hbase : ∀ U ⊆ T, 2 ^ (k / 2) ≤ U.card → b ≤ spanDim (values e '' (U : Set (V a)))) :
    k ^ j * b ≤ (20 * d) ^ j * spanDim (values d '' (T : Set (V a))) := by
  let n := k / (10 * d)
  have hbudget : 10 * (j * n) ≤ k := by
    rw [← Nat.mul_assoc]
    have hj : j ≤ d := by omega
    exact (Nat.mul_le_mul_right n (Nat.mul_le_mul_left 10 hj)).trans (Nat.mul_div_le _ _)
  have hsize : 2 ^ (2 * (j * n) + 2) ≤ T.card :=
    (Nat.pow_le_pow_right Nat.two_pos (by omega)).trans hT
  have hcuts : n ^ j * b ≤ spanDim (values (e + j) '' (T : Set (V a))) := by
    apply hc a e j n b T hsize
    intro U hUT hU
    apply hbase U hUT
    have hfactor : 0 < 2 ^ (2 * (j * n)) := Nat.pow_pos Nat.two_pos
    apply Nat.le_of_mul_le_mul_left _ hfactor
    rw [← pow_add]
    exact (Nat.pow_le_pow_right Nat.two_pos (by omega)).trans (hT.trans hU)
  have hscale : k ≤ 20 * d * n := by
    have hpos : 0 < 10 * d := by omega
    have hn : 0 < n := Nat.div_pos hk hpos
    calc
      k ≤ 10 * d * (n + 1) := (Nat.lt_mul_div_succ k hpos).le
      _ ≤ 10 * d * (2 * n) := Nat.mul_le_mul_left _ (by omega)
      _ = 20 * d * n := by rw [← Nat.mul_assoc, Nat.mul_right_comm 10 d 2]
  rw [hdeg] at hcuts
  calc
    k ^ j * b ≤ (20 * d * n) ^ j * b :=
      Nat.mul_le_mul_right b (Nat.pow_le_pow_left hscale j)
    _ = (20 * d) ^ j * (n ^ j * b) := by rw [mul_pow, Nat.mul_assoc]
    _ ≤ _ := Nat.mul_le_mul_left _ hcuts

/-- Cutting down to degree zero gives a rank bound of order `h ^ j`.
For small `h` the constant monomial alone suffices. -/
theorem evaluation_rank_of_cuts (j : ℕ) (hj : 1 ≤ j) (hc : EvaluationCuts) :
    EvaluationRank j := by
  refine ⟨(20 * j) ^ j, Nat.pow_pos (by omega), ?_⟩
  intro a h _ S hS
  by_cases hlarge : 10 * j ≤ h
  · have hsize : 2 ^ (h - 2) ≤ S.card :=
      (Nat.pow_le_pow_right Nat.two_pos (Nat.sub_le h 2)).trans hS
    rw [← Nat.mul_one (h ^ j)]
    apply rank_from_large_subsets hc hj (Nat.zero_add j) hlarge hsize
    intro U _ hU
    exact one_le_evaluation_rank 0 (Finset.card_pos.mp ((Nat.pow_pos Nat.two_pos).trans_le hU))
  · have hne := Finset.card_pos.mp ((Nat.pow_pos Nat.two_pos).trans_le hS)
    exact (Nat.pow_le_pow_left (show h ≤ 20 * j by omega) j).trans
      (Nat.le_mul_of_pos_right _ (one_le_evaluation_rank j hne))

/-- For a spread set, cuts down to degree one retain a factor of the ambient
dimension because the singleton monomials recover the points. -/
theorem spread_rank_of_cuts (d : ℕ) (hd : 2 ≤ d) (hc : EvaluationCuts) :
    SpreadRank d := by
  refine ⟨4 * (20 * d) ^ (d - 1), 10 * d, Nat.mul_pos (by decide) (Nat.pow_pos (by omega)), ?_⟩
  intro a k hk _ S hS T hTS hT
  have hbase : ∀ U ⊆ T, 2 ^ (k / 2) ≤ U.card →
      a / 4 + 1 ≤ spanDim (values 1 '' (U : Set (V a))) := by
    intro U hUT hU
    have hspan := hS U (hUT.trans hTS) hU
    exact le_trans (by omega) (spanDim_le_linear_evaluation_rank (U : Set (V a)))
  have hdeg : 1 + (d - 1) = d := by omega
  have hrank := rank_from_large_subsets hc (by omega) hdeg hk hT hbase
  calc
    a * k ^ (d - 1) ≤ 4 * (a / 4 + 1) * k ^ (d - 1) := Nat.mul_le_mul_right _ (by omega)
    _ = 4 * (k ^ (d - 1) * (a / 4 + 1)) := by rw [Nat.mul_assoc, Nat.mul_comm (a / 4 + 1)]
    _ ≤ _ := by
      rw [Nat.mul_assoc 4 ((20 * d) ^ (d - 1))]
      exact Nat.mul_le_mul_left 4 hrank

end PolynomialSums
