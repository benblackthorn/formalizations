/-
Copyright (c) 2026 Benedek Blackthorn. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benedek Blackthorn
-/
module

import Mathlib.Data.Set.Card.Arithmetic
import Mathlib.Data.Fintype.BigOperators
public import HadamardCount.Counting.SingleScale.AnchorCodes

/-!
# Counting through anchor codes

`AnchorCodeInFull n S α` records at most `S` anchor indices and their rows with
entries in `α`. For `n ≥ 1` and finite, nonempty `α`, there are at most
`(S + 1) (n |α|^n)^S` such records. If every matrix of
a family has an anchor code that decodes from such a record, the family has at most
(number of records) × (bound for one anchor code) elements (`anchor_family_bound`).
-/

public section

namespace HadamardCount.SingleScale
open Counting
open scoped BigOperators

/-- Records of at most `S` anchor indices, each with its row in the letters `α`. -/
abbrev AnchorCodeInFull (n S : ℕ) (α : Type*) :=
  Σ s : Fin (S+1), (Fin s.val → Fin n) × (Fin s.val → Fin n → α)

/-- For `n ≥ 1` and finite, nonempty `α`, there are at most `(S + 1) (n |α|^n)^S`
records with at most `S` anchors. -/
theorem anchorCodeInFull_card {α : Type*} [Fintype α] {n S : ℕ}
    (hn : 1 ≤ n) (ha : 1 ≤ Fintype.card α) :
    Fintype.card (AnchorCodeInFull n S α) ≤ (S+1) * (n*(Fintype.card α)^n)^S := by
  classical
  have hcard : Fintype.card (AnchorCodeInFull n S α) =
      ∑ s : Fin (S+1), (n*(Fintype.card α)^n)^s.val := by
    rw [Fintype.card_sigma]
    refine Finset.sum_congr rfl (fun s _ => ?_)
    rw [Fintype.card_prod, Fintype.card_pi, Fintype.card_pi]
    simp [Finset.prod_const, Fintype.card_fin, mul_pow]
  rw [hcard]
  have hp : 1 ≤ n * (Fintype.card α)^n :=
    one_le_mul_of_one_le_of_one_le hn (one_le_pow₀ ha)
  calc
    _ ≤ ∑ _s : Fin (S+1), (n*(Fintype.card α)^n)^S :=
      Finset.sum_le_sum (fun s _ => pow_le_pow_right₀ hp (Nat.le_of_lt_succ s.isLt))
    _ = _ := by simp

/-- Let every matrix of `T` have squared Frobenius norm at most `n²`, Gram matrix `G`,
and an anchor code under `f` that `decode` gives from some index. If each anchor code
has at most `factor` realizations, then `T` has at most `|Idx| · factor` elements. -/
theorem anchor_family_bound {n S : ℕ} {G : ZMat n n} {Idx : Type*} [Fintype Idx]
    (f : ZMat n n → AnchorCode n S) (decode : Idx → AnchorCode n S)
    (T : Set (ZMat n n)) (factor : ℝ)
    (hcover : ∀ X ∈ T, natNormSq X ≤ n^2 ∧ rowGram X = G ∧ ∃ k : Idx, f X = decode k)
    (hest : ∀ τ, ((anchorCodeRealizations f G τ).ncard : ℝ) ≤ factor) :
    (T.ncard : ℝ) ≤ (Fintype.card Idx : ℝ)*factor := by
  classical
  let A (k : Idx) := anchorCodeRealizations f G (decode k)
  have hf (k : Idx) : (A k).Finite :=
    (Counting.realizations_finite n n G).subset (fun _ hX => hX.2.1)
  have hsub : T ⊆ ⋃ k : Idx, A k := by
    intro X hX
    obtain ⟨hE,hG,k,hk⟩ := hcover X hX
    exact Set.mem_iUnion.mpr ⟨k,hE,hG,hk⟩
  have hc : T.ncard ≤ ∑ k : Idx, (A k).ncard := by
    refine (Set.ncard_le_ncard hsub (Set.finite_iUnion hf)).trans ?_
    simpa using Finset.set_ncard_biUnion_le (Finset.univ : Finset Idx) A
  have hcR : (T.ncard : ℝ) ≤ ∑ k : Idx, ((A k).ncard : ℝ) := by exact_mod_cast hc
  calc
    _ ≤ ∑ k : Idx, ((A k).ncard : ℝ) := hcR
    _ ≤ ∑ _k : Idx, factor := Finset.sum_le_sum (fun k _ => hest (decode k))
    _ = _ := by simp

end HadamardCount.SingleScale
