module

public import PSGeometry
import PSProgramsProofsBasic
import PSProgramsProofsCut
import PSRare

/-! Exact computation and agreement bounds for strongly read-once linear programs. -/

public section
noncomputable section
open Classical
namespace PolynomialSums

variable {n s k b : ℕ} {P : Program n s} {r : Fin s} {f : V n → F}

private theorem branch_count (s : ℕ) : Fintype.card (Fin s × F) = 2 * s := by
  rw [Fintype.card_prod, Fintype.card_fin, ZMod.card, mul_comm]

private theorem sum_part_card (hr : P.root = .inl r) (hk : 1 ≤ k) (hn : 2 * k ≤ n) :
    ∑ e, (P.cutPart (P.beforeRankCut k) e).card = 2 ^ n := by
  simpa only [Finset.sum_const, smul_eq_mul, mul_one, cube_size] using
    Program.sum_cutPart hr (Program.beforeRankCut_root hr hk hn) (P.beforeRankCut_back k)
      (fun _ => (1 : ℕ))

private def IsSumPart (P : Program n s) (k : ℕ) (M : Finset (V n)) : Prop :=
  ∃ (A B : Finset (V n)) (g : V n → F),
    2 ^ k ≤ A.card ∧ 2 ^ k ≤ B.card ∧
    M = (A ×ˢ B).image (fun p => p.1 + p.2) ∧ M.card = A.card * B.card ∧
    ∀ x ∈ A, ∀ y ∈ B, P.run (x + y) = g y

private theorem large_cut_part (geo : LargePartDecomposition)
    (hk : 1 ≤ k) (hn : 2 * k ≤ n) (strong : P.IsStrong) {e : Fin s × F}
    (large : 2 ^ (2 * k) ≤ (P.cutPart (P.beforeRankCut k) e).card) :
    IsSumPart P k (P.cutPart (P.beforeRankCut k) e) := by
  have pos := lt_of_lt_of_le (Nat.two_pow_pos _) large
  obtain ⟨W, hd, hp, hw, hmem, hout⟩ :=
    Program.cutPart_spans strong (Finset.card_pos.mp pos)
  exact geo n k hk hn _ W hd hp hw _ P.run large hmem hout

private theorem sink_part (geo : LargePartDecomposition)
    (hk : 1 ≤ k) (hn : 2 * k ≤ n) {c : F} (hr : P.root = .inr c) :
    IsSumPart P k Finset.univ := by
  refine geo n k hk hn ⊥ ⊥ disjoint_bot_right ?_ ?_ Finset.univ P.run ?_ ?_ ?_
  · rw [finrank_bot]
    exact Nat.zero_le _
  · rw [finrank_bot]
    exact Nat.zero_le _
  · rw [cube_size]
    exact Nat.pow_le_pow_right (by decide) hn
  · exact fun _ _ y _ => Finset.mem_univ y
  · intro x _ y _ _
    rw [Program.run, Program.run, hr, P.runFrom_inr, P.runFrom_inr]

private theorem IsSumPart.splits {M : Finset (V n)}
    (part : IsSumPart P k M) (computes : P.run = f) :
    Splits k (fun x y => f (x + y)) := by
  obtain ⟨A, B, g, hA, hB, _, _, hout⟩ := part
  refine ⟨A, B, 0, 0, g, hA, hB, ?_⟩
  intro x hx y hy
  simpa only [computes, LinearMap.zero_apply, Pi.zero_apply, zero_add] using hout x hx y hy

/-- Each stopping branch has fewer than `2 ^ (2 * k)` inputs under exact
computation of a function whose sum table does not split. -/
theorem strong_program_lower_of_partition (geo : LargePartDecomposition) : StrongProgramLower := by
  intro n k f hk hn noSplit s P strong computes
  cases hr : P.root with
  | inr c => exact False.elim (noSplit ((sink_part geo hk hn hr).splits computes))
  | inl r =>
    have small : ∀ e, (P.cutPart (P.beforeRankCut k) e).card < 2 ^ (2 * k) := by
      intro e
      exact lt_of_not_ge fun h => noSplit ((large_cut_part geo hk hn strong h).splits computes)
    calc
      2 ^ n = ∑ e, (P.cutPart (P.beforeRankCut k) e).card := (sum_part_card hr hk hn).symm
      _ < ∑ _ : Fin s × F, 2 ^ (2 * k) :=
        Finset.sum_lt_sum_of_nonempty ⟨(r, 0), Finset.mem_univ _⟩ (fun e _ => small e)
      _ = 2 * s * 2 ^ (2 * k) := by
        rw [Finset.sum_const, smul_eq_mul, Finset.card_univ, branch_count]

private def score (P : Program n s) (f : V n → F) (x : V n) : ℝ :=
  if P.run x = f x then 1 else -1

private theorem IsSumPart.score_le {M : Finset (V n)} (part : IsSumPart P k M)
    (bias : SumsetSignBound k b f) :
    ∑ x ∈ M, score P f x ≤ 1 / 2 ^ b * M.card := by
  obtain ⟨A, B, g, hA, hB, image, size, hout⟩ := part
  have pos : 0 < (A.card : ℝ) * B.card :=
    mul_pos (Nat.cast_pos.mpr ((Nat.two_pow_pos k).trans_le hA))
      (Nat.cast_pos.mpr ((Nat.two_pow_pos k).trans_le hB))
  have inj : Set.InjOn (fun p : V n × V n => p.1 + p.2) ↑(A ×ˢ B) := by
    apply Finset.card_image_iff.mp
    rw [← image, size, Finset.card_product]
  calc
    ∑ x ∈ M, score P f x =
        ∑ x ∈ A, ∑ y ∈ B, if f (x + y) = g y then (1 : ℝ) else -1 := by
      rw [image, Finset.sum_image inj, Finset.sum_product]
      refine Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun y hy => ?_
      simp only [score, hout x hx y hy, eq_comm]
    _ ≤ 1 / 2 ^ b * M.card := by
      rw [size, Nat.cast_mul]
      exact (div_le_iff₀ pos).mp ((le_abs_self _).trans (bias A B hA hB g))

private theorem part_score_le (geo : LargePartDecomposition)
    (hk : 1 ≤ k) (hn : 2 * k ≤ n) (bias : SumsetSignBound k b f)
    (strong : P.IsStrong) (e : Fin s × F) :
    ∑ x ∈ P.cutPart (P.beforeRankCut k) e, score P f x ≤
      1 / 2 ^ b * (P.cutPart (P.beforeRankCut k) e).card + 2 ^ (2 * k) := by
  by_cases large : 2 ^ (2 * k) ≤ (P.cutPart (P.beforeRankCut k) e).card
  · exact ((large_cut_part geo hk hn strong large).score_le bias).trans
      (le_add_of_nonneg_right (pow_nonneg zero_le_two _))
  let M := P.cutPart (P.beforeRankCut k) e
  calc
    ∑ x ∈ M, score P f x ≤ ∑ _x ∈ M, (1 : ℝ) := by
      refine Finset.sum_le_sum fun x _ => ?_
      unfold score
      split
      · exact le_rfl
      · exact neg_le_self zero_le_one
    _ = (M.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]
    _ ≤ 2 ^ (2 * k) := by
      have h : M.card ≤ 2 ^ (2 * k) := (lt_of_not_ge large).le
      simpa only [Nat.cast_pow, Nat.cast_two] using (Nat.cast_le (α := ℝ)).mpr h
    _ ≤ 1 / 2 ^ b * M.card + 2 ^ (2 * k) :=
      le_add_of_nonneg_left (mul_nonneg (div_nonneg zero_le_one (pow_nonneg zero_le_two _))
        (Nat.cast_nonneg _))

private theorem total_score_le (geo : LargePartDecomposition)
    (hk : 1 ≤ k) (hn : 2 * k ≤ n) (bias : SumsetSignBound k b f) (strong : P.IsStrong) :
    ∑ x, score P f x ≤ 1 / 2 ^ b * 2 ^ n + 2 * s * 2 ^ (2 * k) := by
  cases hr : P.root with
  | inr c =>
    have h := (sink_part geo hk hn hr).score_le bias
    rw [cube_size, Nat.cast_pow, Nat.cast_two] at h
    exact h.trans (le_add_of_nonneg_right
      (mul_nonneg (mul_nonneg zero_le_two (Nat.cast_nonneg _)) (pow_nonneg zero_le_two _)))
  | inl r =>
    rw [← Program.sum_cutPart hr (Program.beforeRankCut_root hr hk hn)
      (P.beforeRankCut_back k)]
    apply le_of_le_of_eq (Finset.sum_le_sum (fun e _ => part_score_le geo hk hn bias strong e))
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Nat.cast_sum, sum_part_card hr hk hn,
      Finset.sum_const, nsmul_eq_mul, Finset.card_univ, branch_count, Nat.cast_mul,
      Nat.cast_pow, Nat.cast_two]

private theorem total_score_eq (P : Program n s) (f : V n → F) :
    ∑ x, score P f x = 2 * (Nat.card {x : V n // P.run x = f x} : ℝ) - 2 ^ n := by
  calc
    ∑ x, score P f x =
        ∑ x, (2 * (if P.run x = f x then (1 : ℝ) else 0) - 1) := by
      refine Finset.sum_congr rfl fun x _ => ?_
      unfold score
      split <;> norm_num
    _ = _ := by
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_boole, Finset.sum_const,
        nsmul_eq_mul, mul_one, cube_size, Nat.cast_pow, Nat.cast_two,
        Nat.card_eq_fintype_card, Fintype.card_subtype]

/-- The signed advantage on large parts is bounded by the bias. Charging each
remaining branch at most `2 ^ (2 * k)` words gives the uniform agreement bound. -/
theorem strong_program_agreement_of_partition (geo : LargePartDecomposition) :
    StrongProgramAgreement := by
  intro n k b f hk hn _ bias s P strong
  have h := total_score_le geo hk hn bias strong
  rw [total_score_eq] at h
  have pos : (0 : ℝ) < 2 ^ n := pow_pos zero_lt_two _
  rw [div_le_iff₀ pos, add_mul, div_mul_cancel₀ _ pos.ne', pow_succ (2 : ℝ) b,
    div_mul_eq_div_div]
  have excess : (Nat.card {x : V n // P.run x = f x} : ℝ) -
      (1 / 2 + 1 / 2 ^ b / 2) * 2 ^ n ≤ (s : ℝ) * 2 ^ (2 * k) := by
    linarith only [h]
  exact sub_le_iff_le_add'.mp excess

end PolynomialSums
