/-
Copyright (c) 2026 Benedek Blackthorn. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benedek Blackthorn
-/
module

public import HadamardCount.Counting.SingleScale.AnchorUnion
public import HadamardCount.Counting.CodedRows

/-!
# The single-scale count for coded rows

A square matrix with coded rows has squared Frobenius norm at most `n²`, and its
anchor rows are recorded by their words of `n` bits. With `AnchorCodeEstimate`, the
realizations of `G` with coded rows number at most `(S + 1) (n 2ⁿ)^S` times
`anchorCodeFactor n b₀ R w` (`coded_at_scale`).
-/

public section

namespace HadamardCount.SingleScale
open Counting
open scoped BigOperators

private def decodeBitCode {n S : ℕ} (u : AnchorCodeInFull n S Bool) : AnchorCode n S :=
  ⟨u.1, u.2.1, fun k => Counting.FullRowCode.decode (u.2.2 k)⟩

private noncomputable def encodeBitCode {n S : ℕ} (τ : AnchorCode n S) :
    AnchorCodeInFull n S Bool :=
  ⟨τ.1, τ.2.1, fun k => Counting.FullRowCode.encode (τ.2.2 k)⟩

private theorem bitCode_roundtrip {n S : ℕ} (τ : AnchorCode n S)
    (h : ∀ k, ∃ b, Counting.FullRowCode.decode b = τ.2.2 k) :
    decodeBitCode (encodeBitCode τ) = τ := by
  rcases τ with ⟨s,is,xs⟩
  have hr : (fun k => Counting.FullRowCode.decode (Counting.FullRowCode.encode (xs k))) = xs :=
    funext (fun k => Counting.FullRowCode.roundtrip (h k))
  change (⟨s, is, fun k =>
    Counting.FullRowCode.decode (Counting.FullRowCode.encode (xs k))⟩ : AnchorCode n S) =
    ⟨s, is, xs⟩
  rw [hr]

/-- A matrix with coded rows has squared Frobenius norm at most `n²`. -/
theorem natNormSq_le_of_codedRows {n : ℕ} {X : ZMat n n} (h : Counting.CodedRows X) :
    natNormSq X ≤ n^2 := by
  have he : (natNormSq X : ℝ) = ((Matrix.trace (rowGram X) : ℤ) : ℝ) := by
    simpa only [Int.cast_natCast] using congrArg (fun a : ℤ => (a : ℝ)) (natNormSq_cast X)
  have eb : (natNormSq X : ℝ) ≤ (n:ℝ)^2 := by
    rw [he]
    change ((∑ i, rowGram X i i : ℤ) : ℝ) ≤ _
    rw [Int.cast_sum]
    calc
      _ ≤ ∑ _i : Fin n, (n : ℝ) := by
        refine Finset.sum_le_sum (fun i _ => ?_)
        rw [Counting.rowGram_diag, Int.cast_sum]
        simpa only [Int.cast_pow] using (h i).2
      _ = _ := by simp [pow_two]
  exact_mod_cast eb

/-- Under `AnchorCodeEstimate`, the realizations of `G` with coded rows number at most
`(S + 1) (n 2ⁿ)^S · anchorCodeFactor n b₀ R w`, where `S = n / b₀ + ⌊n log R / w⌋`. -/
theorem coded_at_scale (H : AnchorCodeEstimate) {n b₀ : ℕ} {R w : ℝ}
    (hn : 1 ≤ n) (hR : 1 < R) (hw : 0 < w) (hb : 1 ≤ b₀) (G : ZMat n n) :
    let S := n/b₀ + Nat.floor ((n:ℝ)*Real.log R/w)
    (Counting.codedCount n G : ℝ) ≤ ((S:ℝ)+1)*((n:ℝ)*(2:ℝ)^n)^S*anchorCodeFactor n b₀ R w := by
  let S := n/b₀ + Nat.floor ((n:ℝ)*Real.log R/w)
  obtain ⟨f,hrow,hest⟩ := H hR hw hb
  have hc : (Counting.codedCount n G : ℝ) ≤
      (Fintype.card (AnchorCodeInFull n S Bool) : ℝ) * anchorCodeFactor n b₀ R w := by
    apply anchor_family_bound (G := G) f decodeBitCode (Counting.codedRealizations n G)
      (anchorCodeFactor n b₀ R w)
    · intro X hX
      refine ⟨natNormSq_le_of_codedRows hX.1, hX.2, encodeBitCode (f X), ?_⟩
      refine (bitCode_roundtrip (f X) (fun k => ?_)).symm
      have hr : (f X).2.2 k = X ((f X).2.1 k) := funext (hrow X k)
      rw [hr]
      exact (hX.1 _).1
    · exact hest G
  have hcard : (Fintype.card (AnchorCodeInFull n S Bool) : ℝ) ≤ ((S:ℝ)+1)*((n:ℝ)*(2:ℝ)^n)^S :=
    by
    have h' := anchorCodeInFull_card (α := Bool) (S := S) hn (by simp)
    simp only [Fintype.card_bool] at h'
    exact_mod_cast h'
  exact hc.trans (mul_le_mul_of_nonneg_right hcard
    (CodeCountArithmetic.anchorProjectionFactor_nonneg n b₀ R w n))

end HadamardCount.SingleScale
