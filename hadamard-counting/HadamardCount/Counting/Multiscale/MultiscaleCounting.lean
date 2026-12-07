/-
Copyright (c) 2026 Benedek Blackthorn. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benedek Blackthorn
-/
module

public import HadamardCount.Counting.Multiscale.MultiscalePrefixes
public import HadamardCount.Counting.SingleScale.CodeCount

/-!
# The multiscale count for square matrices with coded rows

For sufficiently large `n`, `codeCount_le_large` bounds the number of square
realizations of `G` with rows in a given code by `2^{C n² / log(n + 2)}`.
The bound holds uniformly over row codes (`RowCode`). The proof groups realizations
by their multiscale skeleton and bounds the size of each group by a product of
stage bounds (Step 4 of Theorem 3.1).

The theorem `square_sign_realization_count_le_large` gives the bound for sign
realizations by using `signRowCode`.
-/

public section

namespace HadamardCount.Multiscale

open Module Real Matrix
open ReverseMinkowski
open Submission.QuotientLattice
open SingleScale
open scoped Real BigOperators InnerProductSpace RealInnerProductSpace

section MultiscaleCounting

private theorem stage_zero_ncard_le {n T k₀ : ℕ} [RowCode n] (hn : 2 ≤ n) (hk₀ : 1 ≤ k₀)
    (G : Matrix (Fin n) (Fin n) ℤ) (σ : MultiscaleSkeleton n T (rCap n T k₀)) :
    let sameCode : Set (Matrix (Fin n) (Fin n) ℤ) :=
      {X | RowsInCode X ∧ X * Xᵀ = G ∧ multiscaleSkeleton hn hk₀ X = σ}
    let F₁ := projPrefix σ 1 '' sameCode
    F₁.Finite ∧ (F₁.ncard : ℝ) ≤ 1 := by
  classical
  dsimp only
  let sameCode : Set (Matrix (Fin n) (Fin n) ℤ) :=
    {X | RowsInCode X ∧ X * Xᵀ = G ∧ multiscaleSkeleton hn hk₀ X = σ}
  let F₁ := projPrefix σ 1 '' sameCode
  have hfin_fib : sameCode.Finite :=
    (finite_codeRealizations n G).subset (fun X hX => ⟨hX.1, hX.2.1⟩)
  have hfin_F₁ : F₁.Finite := hfin_fib.image _
  refine ⟨hfin_F₁, ?_⟩
  have hsub : F₁.Subsingleton := by
    rintro p₁ ⟨X₁, hX₁, rfl⟩ p₂ ⟨X₂, hX₂, rfl⟩
    ext i
    by_cases hi : ∃ k : Fin σ.2.1.1.val, k.val < prefixCount σ 1 ∧ σ.2.1.2.1 k = i
    · rcases hi with ⟨k, hk_lt, rfl⟩
      have hk0 : k.val < (σ.1 ⟨0, Nat.zero_lt_succ T⟩).val := by
        have hp1 : prefixCount σ 1 = (σ.1 ⟨0, Nat.zero_lt_succ T⟩).val := by
          change prefixCount σ (0 + 1) = _
          rw [prefixCount_succ σ ⟨0, Nat.zero_lt_succ T⟩, prefixCount_zero, zero_add]
        omega
      rcases stage_anchor_row_det hn hk₀ hX₁.1 hX₁.2.2 k (Or.inl hk0) with ⟨r₁,
        hr₁_idx, hr₁⟩
      rcases stage_anchor_row_det hn hk₀ hX₂.1 hX₂.2.2 k (Or.inl hk0) with ⟨r₂,
        hr₂_idx, hr₂⟩
      have hr_eq : r₁ = r₂ := Fin.ext (hr₁_idx.trans hr₂_idx.symm)
      have hrow_eq : (fun j => X₁ (σ.2.1.2.1 k) j) = (fun j => X₂ (σ.2.1.2.1 k) j) := by
        rw [← hr₁, ← hr₂, hr_eq]
      unfold projPrefix
      rw [ite_eq_left ⟨k, hk_lt, rfl⟩, ite_eq_left ⟨k, hk_lt, rfl⟩, hrow_eq]
    · unfold projPrefix
      rw [ite_eq_right hi, ite_eq_right hi]
  have hnat : F₁.ncard ≤ 1 := by
    rcases F₁.eq_empty_or_nonempty with h_empty | ⟨q, hq⟩
    · rw [h_empty, Set.ncard_empty]
      exact zero_le_one
    · have hsingle : F₁ = {q} := by
        ext p
        exact ⟨fun hp => hsub hp hq, fun hp => (Set.mem_singleton_iff.mp hp) ▸ hq⟩
      rw [hsingle, Set.ncard_singleton]
  exact_mod_cast hnat

private noncomputable def stageFactor (n k₀ t : ℕ) : ℝ :=
  translateBound n (dyadicR t) * dualBound n k₀ (wThresh n t) (dyadicR t)

private theorem stageFactor_nonneg (n k₀ t : ℕ) : 0 ≤ stageFactor n k₀ t := by
  unfold stageFactor translateBound dualBound
  positivity

private theorem prefix_chain_ncard_le {n T k₀ : ℕ} [RowCode n] (hn : 2 ≤ n)
    (hk₀ : 1 ≤ k₀)
    (G : Matrix (Fin n) (Fin n) ℤ) (σ : MultiscaleSkeleton n T (rCap n T k₀)) :
    ∀ m : ℕ, m ≤ T →
      let sameCode : Set (Matrix (Fin n) (Fin n) ℤ) :=
        {X | RowsInCode X ∧ X * Xᵀ = G ∧ multiscaleSkeleton hn hk₀ X = σ}
      let Fm := projPrefix σ (m + 1) '' sameCode
      Fm.Finite ∧ (Fm.ncard : ℝ) ≤
        ∏ t ∈ Finset.univ.filter (fun t : Fin T => t.val < m),
          (stageFactor n k₀ t.val) ^ (detCount σ t)
  | 0, _ => by
    have h0 := stage_zero_ncard_le hn hk₀ G σ
    refine ⟨h0.1, ?_⟩
    have hfilt : Finset.univ.filter (fun t : Fin T => t.val < 0) = ∅ := by
      ext t
      simp
    rw [hfilt, Finset.prod_empty]
    exact h0.2
  | m + 1, hm => by
    have ih := prefix_chain_ncard_le hn hk₀ G σ m (Nat.le_of_succ_le hm)
    let t₀ : Fin T := ⟨m, by omega⟩
    have htr := stage_transition_ncard_le hn hk₀ G σ t₀
    refine ⟨htr.2.1, ?_⟩
    have hsplit : Finset.univ.filter (fun t : Fin T => t.val < m + 1) =
        insert t₀ (Finset.univ.filter (fun t : Fin T => t.val < m)) := by
      ext t
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
      dsimp only [t₀]
      omega
    rw [hsplit, Finset.prod_insert (by simp [t₀])]
    have hfac_nn : 0 ≤ (stageFactor n k₀ m) ^ (detCount σ t₀) :=
      pow_nonneg (stageFactor_nonneg n k₀ m) _
    calc
      ((projPrefix σ (m + 2) '' {X | RowsInCode X ∧ X * Xᵀ = G ∧
        multiscaleSkeleton hn hk₀ X = σ}).ncard : ℝ)
          ≤ ((projPrefix σ (m + 1) '' {X | RowsInCode X ∧ X * Xᵀ = G ∧
            multiscaleSkeleton hn hk₀ X = σ}).ncard : ℝ) *
              (stageFactor n k₀ m) ^ (detCount σ t₀) := htr.2.2
      _ ≤ (∏ t ∈ Finset.univ.filter (fun t : Fin T => t.val < m),
              (stageFactor n k₀ t.val) ^ (detCount σ t)) *
            (stageFactor n k₀ m) ^ (detCount σ t₀) :=
          mul_le_mul_of_nonneg_right ih.2 hfac_nn
      _ = (stageFactor n k₀ t₀.val) ^ (detCount σ t₀) *
            ∏ t ∈ Finset.univ.filter (fun t : Fin T => t.val < m),
              (stageFactor n k₀ t.val) ^ (detCount σ t) := by
          rw [mul_comm]

private theorem realizations_ncard_le_large {n T k₀ : ℕ} [RowCode n] (hn : 2 ≤ n)
    (hk₀ : 1 ≤ k₀)
    (G : Matrix (Fin n) (Fin n) ℤ) (σ : MultiscaleSkeleton n T (rCap n T k₀)) :
    let sameCode : Set (Matrix (Fin n) (Fin n) ℤ) :=
      {X | RowsInCode X ∧ X * Xᵀ = G ∧ multiscaleSkeleton hn hk₀ X = σ}
    sameCode.Finite ∧
    (sameCode.ncard : ℝ) ≤
      (∏ t : Fin T, (stageFactor n k₀ t.val) ^ (detCount σ t)) *
        (stageFactor n k₀ T) ^ n := by
  classical
  dsimp only
  let sameCode : Set (Matrix (Fin n) (Fin n) ℤ) :=
    {X | RowsInCode X ∧ X * Xᵀ = G ∧ multiscaleSkeleton hn hk₀ X = σ}
  have hfin_fib : sameCode.Finite :=
    (finite_codeRealizations n G).subset (fun X hX => ⟨hX.1, hX.2.1⟩)
  refine ⟨hfin_fib, ?_⟩
  let F_full := projPrefix σ (T + 1) '' sameCode
  have hchain := prefix_chain_ncard_le hn hk₀ G σ T le_rfl
  have hF_full_fin : F_full.Finite := hchain.1
  have hF_full_bd : (F_full.ncard : ℝ) ≤ ∏ t : Fin T,
    (stageFactor n k₀ t.val) ^ (detCount σ t) := by
    have huniv : Finset.univ.filter (fun t : Fin T => t.val < T) = Finset.univ := by
      ext t; simp
    simpa [huniv] using hchain.2
  let piece : F_full → Set (Matrix (Fin n) (Fin n) ℤ) := fun p =>
    {X ∈ sameCode | projPrefix σ (T + 1) X = p.1}
  have hpiece_bound : ∀ p : F_full,
      (piece p).Finite ∧ ((piece p).ncard : ℝ) ≤ (stageFactor n k₀ T) ^ n := by
    intro p
    have hfin_p : (piece p).Finite := hfin_fib.subset (fun X hX => hX.1)
    refine ⟨hfin_p, ?_⟩
    rcases p.2 with ⟨X₀, hX₀, hp_eq⟩
    have hb := stage_catalogue_ncard_le hn hk₀ le_rfl hX₀.2.1 hX₀.2.2
      hfin_p Subtype.val (id : Fin n → Fin n) (fun X => X.2.1)
      (fun X => X.2.2.trans hp_eq.symm) (fun _ _ h => Subtype.ext h)
    simpa only [Fintype.card_fin, stageFactor] using hb
  have hcover_fib : sameCode ⊆ ⋃ p : F_full, piece p := by
    intro X hX
    exact Set.mem_iUnion.mpr ⟨⟨projPrefix σ (T + 1) X, ⟨X, hX, rfl⟩⟩, hX, rfl⟩
  let : Fintype F_full := hF_full_fin.fintype
  have hfib_le : (sameCode.ncard : ℝ) ≤ (F_full.ncard : ℝ) * (stageFactor n k₀ T) ^ n := by
    simpa only [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq] using
      ncard_le_of_bounded_cover piece hcover_fib hpiece_bound
  exact le_trans hfib_le (mul_le_mul_of_nonneg_right hF_full_bd
    (pow_nonneg (stageFactor_nonneg n k₀ T) n))

/-! ## The bound for large `n` -/

private theorem large_n_skel_card_le {n T k₀ : ℕ}
    (hn_ge : 1000 ≤ n)
    (hL_rpow : Real.log (n : ℝ) ≤ (n : ℝ) ^ (1 / 30 : ℝ))
    (hbig_rpow : (4 * 121 * 1089 : ℝ) ≤ (n : ℝ) ^ (1 / 30 : ℝ))
    (hL_pos : 0 < Real.log (n : ℝ))
    (hn_real : (1000 : ℝ) ≤ (n : ℝ))
    (hn_pos : (0 : ℝ) < (n : ℝ))
    (hlog2_ub : Real.log 2 ≤ 1)
    (hT_le : (T : ℝ) + 1 ≤ 5 * Real.log (n : ℝ))
    (hn_sq_eq : (n : ℝ) ^ 2 = Real.exp (2 * Real.log (n : ℝ)))
    (hrpow_combine : ∀ a b : ℝ, (n : ℝ) ^ a * (n : ℝ) ^ b = (n : ℝ) ^ (a + b))
    (hL2_le_n : 4 * (Real.log (n : ℝ)) ^ 2 ≤ (n : ℝ))
    (hRcap_le : (rCap n T k₀ : ℝ) ≤ 21 * (n : ℝ) / Real.log (n : ℝ)) :
    (Fintype.card (MultiscaleSkeleton n T (rCap n T k₀)) : ℝ) ≤
      Real.exp (24 * ((n : ℝ) ^ 2 / Real.log (n : ℝ))) := by
  let L : ℝ := Real.log (n : ℝ)
  have hcard := card_multiscaleSkeleton (T := T) (R_cap := rCap n T k₀) (by omega : 1 ≤ n)
  have hn1_le_exp : (n : ℝ) + 1 ≤ Real.exp (2 * L) := by
    have h1 : (n : ℝ) + 1 ≤ (n : ℝ) ^ 2 := by nlinarith only [hn_real]
    linarith only [h1, hn_sq_eq]
  have h2n_le_exp : 2 * (n : ℝ) ≤ Real.exp (2 * L) := by
    have h1 : 2 * (n : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith only [hn_real]
    linarith only [h1, hn_sq_eq]
  have h1_term : ((n : ℝ) + 1) ^ (T + 1) ≤ Real.exp ((n : ℝ) ^ 2 / L) := by
    calc ((n : ℝ) + 1) ^ (T + 1) ≤ (Real.exp (2 * L)) ^ (T + 1) :=
          pow_le_pow_left₀ (by positivity) hn1_le_exp _
      _ = Real.exp (((T + 1 : ℕ) : ℝ) * (2 * L)) := by rw [← Real.exp_nat_mul]
      _ ≤ Real.exp ((n : ℝ) ^ 2 / L) := by
          apply Real.exp_le_exp.mpr
          rw [le_div_iff₀ hL_pos]
          have hT' : ((T + 1 : ℕ) : ℝ) ≤ 5 * L := by push_cast; exact hT_le
          have h1 : ((T + 1 : ℕ) : ℝ) * (2 * L) * L ≤ 10 * L ^ 3 := by
            calc ((T + 1 : ℕ) : ℝ) * (2 * L) * L
                ≤ (5 * L) * (2 * L) * L :=
                  mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hT' (by positivity))
                    hL_pos.le
              _ = 10 * L ^ 3 := by ring
          have h2 : 10 * L ^ 3 ≤ (n : ℝ) ^ 2 := by
            have hL3 : L ^ 3 ≤ (n : ℝ) ^ (1 / 10 : ℝ) := by
              have h := pow_le_pow_left₀ hL_pos.le hL_rpow 3
              rw [← Real.rpow_natCast ((n : ℝ) ^ (1 / 30 : ℝ)) 3,
                ← Real.rpow_mul hn_pos.le] at h
              norm_num at h
              exact h
            have h10 : (10 : ℝ) ≤ (n : ℝ) ^ (1 / 30 : ℝ) := by linarith only [hbig_rpow]
            have hmul : 10 * L ^ 3 ≤ (n : ℝ) ^ (1 / 30 : ℝ) * (n : ℝ) ^ (1 / 10 : ℝ) :=
              mul_le_mul h10 hL3 (pow_nonneg hL_pos.le 3) (by positivity)
            have hle2 : (n : ℝ) ^ (1 / 30 : ℝ) * (n : ℝ) ^ (1 / 10 : ℝ) ≤ (n : ℝ) ^ 2 :=
              by
              rw [hrpow_combine]
              calc (n : ℝ) ^ (1 / 30 + 1 / 10 : ℝ) ≤ (n : ℝ) ^ (2 : ℝ) :=
                    Real.rpow_le_rpow_of_exponent_le (by linarith only [hn_real]) (by norm_num)
                _ = (n : ℝ) ^ 2 := Real.rpow_natCast _ 2
            linarith only [hmul, hle2]
          linarith only [h1, h2]
  have h2_term : ((n : ℝ) + 1) * (2 * (n : ℝ)) ^ n ≤ Real.exp ((n : ℝ) ^ 2 / L) := by
    have h_le : ((n : ℝ) + 1) * (2 * (n : ℝ)) ^ n ≤
      Real.exp (2 * L) * (Real.exp (2 * L)) ^ n :=
      mul_le_mul hn1_le_exp (pow_le_pow_left₀ (by positivity) h2n_le_exp n) (by positivity)
        (by positivity)
    have heq : Real.exp (2 * L) * (Real.exp (2 * L)) ^ n = Real.exp ((n : ℝ) * (2 * L) + 2 * L) :=
      by
      rw [← Real.exp_nat_mul, ← Real.exp_add]
      ring_nf
    refine le_trans h_le (heq ▸ Real.exp_le_exp.mpr ?_)
    rw [le_div_iff₀ hL_pos]
    have h1 : ((n : ℝ) * (2 * L) + 2 * L) * L ≤ 3 * (n : ℝ) * L ^ 2 := by
      nlinarith only [hn_real, hL_pos]
    have h2 : 3 * (n : ℝ) * L ^ 2 ≤ (n : ℝ) ^ 2 := by
      have h3 : 3 * L ^ 2 ≤ (n : ℝ) := by linarith only [hL2_le_n, sq_nonneg L]
      nlinarith only [h3, hn_pos]
    linarith only [h1, h2]
  have h3_term : (rCap n T k₀ : ℝ) + 1 ≤ Real.exp ((n : ℝ) ^ 2 / L) := by
    refine le_trans (Real.add_one_le_exp _) (Real.exp_le_exp.mpr ?_)
    have h21 : 21 * (n : ℝ) / L ≤ (n : ℝ) ^ 2 / L := by
      refine div_le_div_of_nonneg_right ?_ hL_pos.le
      nlinarith only [hn_real]
    linarith only [hRcap_le, h21]
  have h4_term : (2 : ℝ) ^ (n * rCap n T k₀) ≤ Real.exp (21 * ((n : ℝ) ^ 2 / L)) := by
    have heq : (2 : ℝ) ^ (n * rCap n T k₀) = Real.exp (((n * rCap n T k₀ : ℕ) :
      ℝ) * Real.log 2) := by
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num), mul_comm (Real.log 2)]
    rw [heq]
    apply Real.exp_le_exp.mpr
    have hmul : ((n * rCap n T k₀ : ℕ) : ℝ) * Real.log 2 ≤
      (n : ℝ) * (21 * (n : ℝ) / L) * 1 := by
      push_cast
      exact mul_le_mul (mul_le_mul_of_nonneg_left hRcap_le hn_pos.le) hlog2_ub
        (by positivity) (by positivity)
    linarith only [hmul, (by ring : (n : ℝ) * (21 * (n : ℝ) / L) * 1 =
      21 * ((n : ℝ) ^ 2 / L))]
  have hprod_skel : ((n : ℝ) + 1) ^ (T + 1) * ((n : ℝ) + 1) * (2 * (n : ℝ)) ^ n *
      ((rCap n T k₀ : ℝ) + 1) * (2 : ℝ) ^ (n * rCap n T k₀) ≤
      Real.exp ((n : ℝ) ^ 2 / L) * Real.exp ((n : ℝ) ^ 2 / L) *
        Real.exp ((n : ℝ) ^ 2 / L) * Real.exp (21 * ((n : ℝ) ^ 2 / L)) := by
    have heq : ((n : ℝ) + 1) ^ (T + 1) * ((n : ℝ) + 1) * (2 * (n : ℝ)) ^ n *
        ((rCap n T k₀ : ℝ) + 1) * (2 : ℝ) ^ (n * rCap n T k₀) =
        ((n : ℝ) + 1) ^ (T + 1) * (((n : ℝ) + 1) * (2 * (n : ℝ)) ^ n) *
          ((rCap n T k₀ : ℝ) + 1) * (2 : ℝ) ^ (n * rCap n T k₀) := by ring
    rw [heq]
    refine mul_le_mul (mul_le_mul (mul_le_mul h1_term h2_term (by positivity) (by positivity))
      h3_term (by positivity) (by positivity)) h4_term (by positivity) (by positivity)
  have hexp_sum : Real.exp ((n : ℝ) ^ 2 / L) * Real.exp ((n : ℝ) ^ 2 / L) *
      Real.exp ((n : ℝ) ^ 2 / L) * Real.exp (21 * ((n : ℝ) ^ 2 / L)) =
      Real.exp (24 * ((n : ℝ) ^ 2 / L)) := by
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    ring_nf
  linarith only [hcard, hprod_skel, hexp_sum]

private theorem large_n_dual_any {n T k₀ : ℕ}
    (hn2 : 2 ≤ n)
    (hL_ge : 1000 ≤ Real.log (n : ℝ))
    (hL_rpow : Real.log (n : ℝ) ≤ (n : ℝ) ^ (1 / 30 : ℝ))
    (hbig_rpow : (4 * 121 * 1089 : ℝ) ≤ (n : ℝ) ^ (1 / 30 : ℝ))
    (hL_pos : 0 < Real.log (n : ℝ))
    (hn_real : (1000 : ℝ) ≤ (n : ℝ))
    (hn_pos : (0 : ℝ) < (n : ℝ))
    (hk₀_real_le : (k₀ : ℝ) ≤ (n : ℝ) ^ (1 / 10 : ℝ))
    (hn_cube_eq : (n : ℝ) ^ 3 = Real.exp (3 * Real.log (n : ℝ)))
    (hdyadic_ub : dyadicR T < 4 * (Real.log (n : ℝ)) ^ 2)
    (hrpow_combine : ∀ a b : ℝ, (n : ℝ) ^ a * (n : ℝ) ^ b = (n : ℝ) ^ (a + b))
    (hL_sq_le_rpow : (Real.log (n : ℝ)) ^ 2 ≤ (n : ℝ) ^ (1 / 15 : ℝ))
    (hL2_le_n : 4 * (Real.log (n : ℝ)) ^ 2 ≤ (n : ℝ)) :
    ∀ t : ℕ, t ≤ T →
      dualBound n k₀ (wThresh n t) (dyadicR t) ≤ Real.exp ((n : ℝ) ^ (3 / 5 : ℝ)) := by
  let L : ℝ := Real.log (n : ℝ)
  intro t ht
  unfold dualBound
  dsimp only
  have hw_lt : wThresh n t < L / 10 := wThresh_lt_log_div_ten hn2 t
  have hR_le : dyadicR t ≤ dyadicR T := by
    unfold dyadicR
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have hR_le_n : dyadicR t ≤ (n : ℝ) := le_trans hR_le (le_trans hdyadic_ub.le hL2_le_n)
  have hR_nn : 0 ≤ dyadicR t := by unfold dyadicR; positivity
  have hσ_le : 10 * (L + 2) ≤ 11 * L := by linarith
  have hexp_w : Real.exp (wThresh n t) ≤ (n : ℝ) ^ (1 / 10 : ℝ) := by
    have h1 : Real.exp (wThresh n t) ≤ Real.exp (L / 10) := Real.exp_le_exp.mpr hw_lt.le
    have h2 : Real.exp (L / 10) = (n : ℝ) ^ (1 / 10 : ℝ) := by
      rw [Real.rpow_def_of_pos hn_pos]
      congr 1
      ring
    linarith
  have hsqrt_k₀ : Real.sqrt (k₀ : ℝ) ≤ (n : ℝ) ^ (1 / 20 : ℝ) := by
    have h1 : Real.sqrt (k₀ : ℝ) ≤ Real.sqrt ((n : ℝ) ^ (1 / 10 : ℝ)) :=
      Real.sqrt_le_sqrt hk₀_real_le
    have h2 : Real.sqrt ((n : ℝ) ^ (1 / 10 : ℝ)) = (n : ℝ) ^ (1 / 20 : ℝ) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hn_pos.le]
      norm_num
    linarith
  have hspan_le : 33 * Real.exp (wThresh n t) * Real.sqrt (k₀ : ℝ) ≤
      33 * (n : ℝ) ^ (3 / 20 : ℝ) := by
    have h1 : 33 * Real.exp (wThresh n t) * Real.sqrt (k₀ : ℝ) ≤
        33 * (n : ℝ) ^ (1 / 10 : ℝ) * (n : ℝ) ^ (1 / 20 : ℝ) := by
      refine mul_le_mul (mul_le_mul_of_nonneg_left hexp_w (by norm_num)) hsqrt_k₀
        (Real.sqrt_nonneg _) (by positivity)
    have h2 : (n : ℝ) ^ (1 / 10 : ℝ) * (n : ℝ) ^ (1 / 20 : ℝ) =
      (n : ℝ) ^ (3 / 20 : ℝ) := by
      rw [hrpow_combine]; norm_num
    linarith [h1, (by linarith [h2] : 33 * (n : ℝ) ^ (1 / 10 : ℝ) * (n : ℝ) ^ (1 / 20 : ℝ) =
      33 * (n : ℝ) ^ (3 / 20 : ℝ))]
  have hspan_sq : (33 * Real.exp (wThresh n t) * Real.sqrt (k₀ : ℝ)) ^ 2 ≤
      1089 * (n : ℝ) ^ (3 / 10 : ℝ) := by
    have h1 := pow_le_pow_left₀ (by positivity) hspan_le 2
    have h2 : (33 * (n : ℝ) ^ (3 / 20 : ℝ)) ^ 2 = 1089 * (n : ℝ) ^ (3 / 10 : ℝ) := by
      rw [mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ (3 / 20 : ℝ)) 2,
        ← Real.rpow_mul hn_pos.le]
      norm_num
    linarith only [h1, h2]
  have harg_le : Real.pi * (10 * (L + 2)) ^ 2 *
      (33 * Real.exp (wThresh n t) * Real.sqrt (k₀ : ℝ)) ^ 2 ≤ (n : ℝ) ^ (2 / 5 : ℝ) := by
    have hpi4 : Real.pi ≤ 4 := Real.pi_lt_four.le
    have hσ2 : (10 * (L + 2)) ^ 2 ≤ 121 * L ^ 2 := by
      have := pow_le_pow_left₀ (by positivity) hσ_le 2
      linarith only [this]
    have h1 : Real.pi * (10 * (L + 2)) ^ 2 *
        (33 * Real.exp (wThresh n t) * Real.sqrt (k₀ : ℝ)) ^ 2 ≤
        4 * 121 * 1089 * L ^ 2 * (n : ℝ) ^ (3 / 10 : ℝ) := by
      have hmul := mul_le_mul (mul_le_mul hpi4 hσ2 (by positivity) (by norm_num)) hspan_sq
        (by positivity) (by positivity)
      linarith only [hmul]
    have h2 : 4 * 121 * 1089 * L ^ 2 * (n : ℝ) ^ (3 / 10 : ℝ) ≤
        (n : ℝ) ^ (1 / 30 : ℝ) * (n : ℝ) ^ (1 / 15 : ℝ) * (n : ℝ) ^ (3 / 10 : ℝ) := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul hbig_rpow hL_sq_le_rpow (sq_nonneg _) (by positivity))
        (Real.rpow_nonneg hn_pos.le _)
    have h3 : (n : ℝ) ^ (1 / 30 : ℝ) * (n : ℝ) ^ (1 / 15 : ℝ) * (n : ℝ) ^ (3 / 10 : ℝ) =
        (n : ℝ) ^ (2 / 5 : ℝ) := by
      rw [hrpow_combine, hrpow_combine]; norm_num
    linarith only [h1, h2, h3]
  have hCball_le : ((3 / 2 : ℝ) * Real.exp (Real.pi * (10 * (L + 2)) ^ 2 *
      (33 * Real.exp (wThresh n t) * Real.sqrt (k₀ : ℝ)) ^ 2)) ^ k₀ ≤
      Real.exp ((n : ℝ) ^ (1 / 10 : ℝ) + (n : ℝ) ^ (1 / 2 : ℝ)) := by
    have h32_exp : (3 / 2 : ℝ) ≤ Real.exp 1 := by linarith only [Real.add_one_le_exp (1 : ℝ)]
    have hbase : (3 / 2 : ℝ) * Real.exp (Real.pi * (10 * (L + 2)) ^ 2 *
        (33 * Real.exp (wThresh n t) * Real.sqrt (k₀ : ℝ)) ^ 2) ≤
        Real.exp (1 + (n : ℝ) ^ (2 / 5 : ℝ)) := by
      rw [Real.exp_add]
      exact mul_le_mul h32_exp (Real.exp_le_exp.mpr harg_le) (Real.exp_pos _).le (Real.exp_pos _).le
    calc ((3 / 2 : ℝ) * Real.exp (Real.pi * (10 * (L + 2)) ^ 2 *
          (33 * Real.exp (wThresh n t) * Real.sqrt (k₀ : ℝ)) ^ 2)) ^ k₀
        ≤ (Real.exp (1 + (n : ℝ) ^ (2 / 5 : ℝ))) ^ k₀ :=
          pow_le_pow_left₀ (by positivity) hbase k₀
      _ = Real.exp ((k₀ : ℝ) * (1 + (n : ℝ) ^ (2 / 5 : ℝ))) := by rw [← Real.exp_nat_mul]
      _ ≤ Real.exp ((n : ℝ) ^ (1 / 10 : ℝ) + (n : ℝ) ^ (1 / 2 : ℝ)) := by
          apply Real.exp_le_exp.mpr
          have hm := mul_le_mul_of_nonneg_right hk₀_real_le
            (by positivity : 0 ≤ 1 + (n : ℝ) ^ (2 / 5 : ℝ))
          have heq : (n : ℝ) ^ (1 / 10 : ℝ) * (1 + (n : ℝ) ^ (2 / 5 : ℝ)) =
              (n : ℝ) ^ (1 / 10 : ℝ) + (n : ℝ) ^ (1 / 2 : ℝ) := by
            rw [mul_one_add, hrpow_combine]
            norm_num
          linarith only [hm, heq]
  have hNrow_pow : ((4 * (Nat.ceil (dyadicR t * Real.sqrt (n : ℝ)) + 1) + 2 : ℕ) :
    ℝ) ^ k₀ ≤
      Real.exp (3 * L * (n : ℝ) ^ (1 / 10 : ℝ)) := by
    have hsqrt_le : Real.sqrt (n : ℝ) ≤ (n : ℝ) := by
      have hn2' : (n : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith only [hn_real]
      exact (Real.sqrt_le_sqrt hn2').trans_eq (Real.sqrt_sq hn_pos.le)
    have hceil : (Nat.ceil (dyadicR t * Real.sqrt (n : ℝ)) : ℝ) ≤ (n : ℝ) ^ 2 + 1 := by
      have h1 := Nat.ceil_lt_add_one (mul_nonneg hR_nn (Real.sqrt_nonneg (n : ℝ)))
      have h2 : dyadicR t * Real.sqrt (n : ℝ) ≤ (n : ℝ) * (n : ℝ) :=
        mul_le_mul hR_le_n hsqrt_le (Real.sqrt_nonneg _) hn_pos.le
      nlinarith only [h1, h2]
    have hbase : ((4 * (Nat.ceil (dyadicR t * Real.sqrt (n : ℝ)) + 1) + 2 : ℕ) : ℝ) ≤
      (n : ℝ) ^ 3 := by
      push_cast
      have hn3 : 4 * ((n : ℝ) ^ 2 + 2) + 2 ≤ (n : ℝ) ^ 3 := by nlinarith only [hn_real]
      linarith only [hceil, hn3]
    have hpow : ((4 * (Nat.ceil (dyadicR t * Real.sqrt (n : ℝ)) + 1) + 2 : ℕ) : ℝ) ^ k₀ ≤
        ((n : ℝ) ^ 3) ^ k₀ := pow_le_pow_left₀ (by positivity) hbase k₀
    have hn3_eq : ((n : ℝ) ^ 3) ^ k₀ = Real.exp ((k₀ : ℝ) * (3 * L)) := by
      rw [hn_cube_eq, ← Real.exp_nat_mul]
    refine le_trans hpow (hn3_eq ▸ Real.exp_le_exp.mpr ?_)
    have hm := mul_le_mul_of_nonneg_right hk₀_real_le (by positivity : 0 ≤ 3 * L)
    linarith only [hm, (by ring : (n : ℝ) ^ (1 / 10 : ℝ) * (3 * L) = 3 * L * (n :
      ℝ) ^ (1 / 10 : ℝ))]
  have hk₀_exp : (k₀ : ℝ) ≤ Real.exp L := by
    have h1 : (k₀ : ℝ) ≤ (n : ℝ) := by
      have h10 : (n : ℝ) ^ (1 / 10 : ℝ) ≤ (n : ℝ) := by
        calc (n : ℝ) ^ (1 / 10 : ℝ) ≤ (n : ℝ) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by linarith only [hn_real]) (by norm_num)
          _ = (n : ℝ) := Real.rpow_one _
      linarith only [hk₀_real_le, h10]
    rwa [Real.exp_log hn_pos]
  have htot : (k₀ : ℝ) *
      ((3 / 2 : ℝ) * Real.exp (Real.pi * (10 * (L + 2)) ^ 2 *
        (33 * Real.exp (wThresh n t) * Real.sqrt (k₀ : ℝ)) ^ 2)) ^ k₀ *
      ((4 * (Nat.ceil (dyadicR t * Real.sqrt (n : ℝ)) + 1) + 2 : ℕ) : ℝ) ^ k₀ ≤
      Real.exp (L + ((n : ℝ) ^ (1 / 10 : ℝ) + (n : ℝ) ^ (1 / 2 : ℝ)) +
        3 * L * (n : ℝ) ^ (1 / 10 : ℝ)) := by
    have hm := mul_le_mul (mul_le_mul hk₀_exp hCball_le (by positivity) (by positivity))
      hNrow_pow (by positivity) (by positivity)
    rw [← Real.exp_add, ← Real.exp_add] at hm
    exact hm
  refine le_trans htot (Real.exp_le_exp.mpr ?_)
  have hn1_10 : (n : ℝ) ^ (1 / 10 : ℝ) ≤ (n : ℝ) ^ (1 / 2 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith only [hn_real]) (by norm_num)
  have hL_le_n12 : L ≤ L * (n : ℝ) ^ (1 / 2 : ℝ) := by
    have h1 : (1 : ℝ) ≤ (n : ℝ) ^ (1 / 2 : ℝ) := by
      calc (1 : ℝ) = (n : ℝ) ^ (0 : ℝ) := (Real.rpow_zero _).symm
        _ ≤ (n : ℝ) ^ (1 / 2 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith only [hn_real]) (by norm_num)
    nlinarith only [h1, hL_pos]
  have hsum_bd : L + ((n : ℝ) ^ (1 / 10 : ℝ) + (n : ℝ) ^ (1 / 2 : ℝ)) +
      3 * L * (n : ℝ) ^ (1 / 10 : ℝ) ≤ 6 * L * (n : ℝ) ^ (1 / 2 : ℝ) := by
    have h2 : (n : ℝ) ^ (1 / 2 : ℝ) ≤ L * (n : ℝ) ^ (1 / 2 : ℝ) := by
      nlinarith only [hL_ge, Real.rpow_nonneg hn_pos.le (1 / 2 : ℝ)]
    have h3 : 3 * L * (n : ℝ) ^ (1 / 10 : ℝ) ≤ 3 * L * (n : ℝ) ^ (1 / 2 : ℝ) :=
      mul_le_mul_of_nonneg_left hn1_10 (by positivity)
    linarith only [hL_le_n12, hn1_10, h2, h3]
  have h6_le : (6 : ℝ) ≤ (n : ℝ) ^ (1 / 15 : ℝ) := by
    have h1 : (n : ℝ) ^ (1 / 30 : ℝ) ≤ (n : ℝ) ^ (1 / 15 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith only [hn_real]) (by norm_num)
    linarith only [hbig_rpow, h1]
  have hfin : 6 * L * (n : ℝ) ^ (1 / 2 : ℝ) ≤ (n : ℝ) ^ (3 / 5 : ℝ) := by
    calc 6 * L * (n : ℝ) ^ (1 / 2 : ℝ)
        ≤ (n : ℝ) ^ (1 / 15 : ℝ) * (n : ℝ) ^ (1 / 30 : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ) :=
          by
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul h6_le hL_rpow hL_pos.le (by positivity))
            (Real.rpow_nonneg hn_pos.le _)
      _ = (n : ℝ) ^ (3 / 5 : ℝ) := by
          rw [hrpow_combine, hrpow_combine]; norm_num
  linarith only [hsum_bd, hfin]

private theorem large_n_arith_bound {n T k₀ : ℕ} [RowCode n]
    (hn_ge : 1000 ≤ n)
    (hL_ge : 1000 ≤ Real.log (n : ℝ))
    (hℓ_ge : 1000 ≤ Real.log (Real.log (n : ℝ)))
    (hℓ_half : 2 * Real.log (Real.log (n : ℝ)) ≤ Real.log (n : ℝ) / 2)
    (hL_rpow : Real.log (n : ℝ) ≤ (n : ℝ) ^ (1 / 30 : ℝ))
    (hbig_rpow : (4 * 121 * 1089 : ℝ) ≤ (n : ℝ) ^ (1 / 30 : ℝ))
    (hT_def : T = Nat.ceil (2 * Real.log (Real.log (n : ℝ)) / Real.log 2))
    (hk₀_def : k₀ = Nat.floor ((n : ℝ) ^ (1 / 10 : ℝ)))
    (G : Matrix (Fin n) (Fin n) ℤ)
    (hn2 : 2 ≤ n) (hk₀_pos : 1 ≤ k₀)
    (hdet_stage : ∀ σ : MultiscaleSkeleton n T (rCap n T k₀),
      (∃ X, X ∈ codeRealizations n G ∧ multiscaleSkeleton hn2 hk₀_pos X = σ) →
      (∀ t : Fin T, (detCount σ t : ℝ) ≤
        100 * ((n : ℝ) * Real.log 2 / Real.log (n : ℝ)) * (Real.sqrt 2) ^ (t.val + 1)) ∧
      (∑ t : Fin T, detCount σ t) ≤ n) :
    (codeCount n G : ℝ) ≤
      (2 : ℝ) ^ ((2 * (50 + 5002 * (1 + (10 + 128 * Real.pi / Real.log 2)))) *
        (n : ℝ) ^ 2 / Real.log ((n : ℝ) + 2)) := by
  let L : ℝ := Real.log (n : ℝ)
  let ℓ : ℝ := Real.log L
  let C_aff : ℝ := 1 + (10 + 128 * Real.pi / Real.log 2)
  have hL_pos : 0 < L := by linarith
  have hℓ_pos : 0 < ℓ := by linarith
  have hn_real : (1000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_ge
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hlog2_lb : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlog2_ub : Real.log 2 ≤ 1 := by
    linarith [Real.log_lt_sub_one_of_pos (by norm_num : (0 : ℝ) < 2) (by norm_num)]
  have hn10_ge : (4 : ℝ) ≤ (n : ℝ) ^ (1 / 10 : ℝ) := by
    have h1 : (n : ℝ) ^ (1 / 30 : ℝ) ≤ (n : ℝ) ^ (1 / 10 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    linarith
  have hk₀_real_le : (k₀ : ℝ) ≤ (n : ℝ) ^ (1 / 10 : ℝ) := by
    rw [hk₀_def]
    exact Nat.floor_le (Real.rpow_nonneg hn_pos.le _)
  have hk₀_real_ge : (1 / 2 : ℝ) * (n : ℝ) ^ (1 / 10 : ℝ) ≤ (k₀ : ℝ) := by
    have hfl : (n : ℝ) ^ (1 / 10 : ℝ) - 1 < (k₀ : ℝ) := by
      rw [hk₀_def]
      exact Nat.sub_one_lt_floor _
    linarith
  have hk₀_ge4 : 4 ≤ k₀ := by
    rw [hk₀_def]
    exact Nat.le_floor hn10_ge
  have hk₀_pos_r : (0 : ℝ) < (k₀ : ℝ) := by exact_mod_cast hk₀_pos
  have hT_le : (T : ℝ) + 1 ≤ 5 * L := by
    have hceil_lt : (T : ℝ) < 2 * ℓ / Real.log 2 + 1 := by
      rw [hT_def]
      exact Nat.ceil_lt_add_one (div_nonneg (mul_nonneg (by norm_num) hℓ_pos.le) (by linarith))
    have hdiv : 2 * ℓ / Real.log 2 ≤ 4 * ℓ := by
      rw [div_le_iff₀ (by linarith)]
      nlinarith
    have hℓ_le_L : ℓ ≤ L := by linarith
    linarith
  have hL_sq_eq : L ^ 2 = Real.exp (2 * ℓ) := by
    calc L ^ 2 = (Real.exp ℓ) ^ 2 := by rw [Real.exp_log hL_pos]
      _ = Real.exp ((2 : ℕ) * ℓ) := (Real.exp_nat_mul ℓ 2).symm
      _ = Real.exp (2 * ℓ) := by norm_cast
  have hn_sq_eq : (n : ℝ) ^ 2 = Real.exp (2 * L) := by
    calc (n : ℝ) ^ 2 = (Real.exp L) ^ 2 := by rw [Real.exp_log hn_pos]
      _ = Real.exp ((2 : ℕ) * L) := (Real.exp_nat_mul L 2).symm
      _ = Real.exp (2 * L) := by norm_cast
  have hn_cube_eq : (n : ℝ) ^ 3 = Real.exp (3 * L) := by
    calc (n : ℝ) ^ 3 = (Real.exp L) ^ 3 := by rw [Real.exp_log hn_pos]
      _ = Real.exp ((3 : ℕ) * L) := (Real.exp_nat_mul L 3).symm
      _ = Real.exp (3 * L) := by norm_cast
  have hdyadic_lb : 2 * L ^ 2 ≤ dyadicR T := by
    have hceil_ge : 2 * ℓ / Real.log 2 ≤ (T : ℝ) := by
      rw [hT_def]
      exact Nat.le_ceil _
    have hmul : 2 * ℓ ≤ (T : ℝ) * Real.log 2 :=
      (div_le_iff₀ (by linarith only [hlog2_lb])).mp hceil_ge
    have hexp_le : L ^ 2 ≤ (2 : ℝ) ^ T := by
      have h2T_eq : (2 : ℝ) ^ T = Real.exp ((T : ℝ) * Real.log 2) := by
        rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num), mul_comm (Real.log 2)]
      rw [hL_sq_eq, h2T_eq]
      exact Real.exp_le_exp.mpr hmul
    calc 2 * L ^ 2 ≤ 2 * (2 : ℝ) ^ T := mul_le_mul_of_nonneg_left hexp_le (by norm_num)
      _ = dyadicR T := by unfold dyadicR; rw [pow_succ']
  have hdyadic_ub : dyadicR T < 4 * L ^ 2 := by
    have hceil_lt : (T : ℝ) < 2 * ℓ / Real.log 2 + 1 := by
      rw [hT_def]
      exact Nat.ceil_lt_add_one (div_nonneg (mul_nonneg (by norm_num) hℓ_pos.le)
        (by linarith only [hlog2_lb]))
    have hmul : (T : ℝ) * Real.log 2 < 2 * ℓ + Real.log 2 := by
      have hlog2_pos : 0 < Real.log 2 := by linarith only [hlog2_lb]
      have h1 := mul_lt_mul_of_pos_right hceil_lt hlog2_pos
      rw [add_mul, div_mul_cancel₀ _ hlog2_pos.ne'] at h1
      simpa only [one_mul] using h1
    have h2T_lt : (2 : ℝ) ^ T < 2 * L ^ 2 := by
      have h2T_eq : (2 : ℝ) ^ T = Real.exp ((T : ℝ) * Real.log 2) := by
        rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num), mul_comm (Real.log 2)]
      have h2_eq : 2 * L ^ 2 = Real.exp (2 * ℓ + Real.log 2) := by
        rw [Real.exp_add, Real.exp_log (by norm_num), ← hL_sq_eq]
        ring
      rw [h2T_eq, h2_eq]
      exact Real.exp_lt_exp.mpr hmul
    calc dyadicR T = 2 * (2 : ℝ) ^ T := by unfold dyadicR; rw [pow_succ']
      _ < 2 * (2 * L ^ 2) := mul_lt_mul_of_pos_left h2T_lt (by norm_num)
      _ = 4 * L ^ 2 := by ring
  have hrpow_combine : ∀ a b : ℝ, (n : ℝ) ^ a * (n : ℝ) ^ b = (n : ℝ) ^ (a + b) :=
    fun a b => (Real.rpow_add hn_pos a b).symm
  have hL_sq_le_rpow : L ^ 2 ≤ (n : ℝ) ^ (1 / 15 : ℝ) := by
    have h := pow_le_pow_left₀ hL_pos.le hL_rpow 2
    rw [← Real.rpow_natCast ((n : ℝ) ^ (1 / 30 : ℝ)) 2, ← Real.rpow_mul hn_pos.le] at h
    norm_num at h
    exact h
  have hL2_le_n : 4 * L ^ 2 ≤ (n : ℝ) := by
    have h4 : (4 : ℝ) ≤ (n : ℝ) ^ (1 / 30 : ℝ) := by linarith only [hbig_rpow]
    have h1 : (n : ℝ) ^ (1 / 30 : ℝ) * (n : ℝ) ^ (1 / 15 : ℝ) =
      (n : ℝ) ^ (1 / 10 : ℝ) := by
      rw [hrpow_combine]; norm_num
    have h2 : (n : ℝ) ^ (1 / 10 : ℝ) ≤ (n : ℝ) := by
      calc (n : ℝ) ^ (1 / 10 : ℝ) ≤ (n : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith only [hn_real]) (by norm_num)
        _ = (n : ℝ) := Real.rpow_one _
    calc 4 * L ^ 2 ≤ (n : ℝ) ^ (1 / 30 : ℝ) * (n : ℝ) ^ (1 / 15 : ℝ) :=
          mul_le_mul h4 hL_sq_le_rpow (sq_nonneg _) (by positivity)
      _ = (n : ℝ) ^ (1 / 10 : ℝ) := h1
      _ ≤ (n : ℝ) := h2
  have hRcap_le : (rCap n T k₀ : ℝ) ≤ 21 * (n : ℝ) / L := by
    have hdiv1 : ((n / k₀ : ℕ) : ℝ) ≤ 2 * (n : ℝ) ^ (9 / 10 : ℝ) := by
      have h1 : ((n / k₀ : ℕ) : ℝ) ≤ (n : ℝ) / (k₀ : ℝ) := by
        rw [le_div_iff₀ hk₀_pos_r]
        exact_mod_cast Nat.div_mul_le_self n k₀
      have h2 : (n : ℝ) / (k₀ : ℝ) ≤ (n : ℝ) / ((1 / 2 : ℝ) * (n :
        ℝ) ^ (1 / 10 : ℝ)) :=
        div_le_div_of_nonneg_left hn_pos.le (by positivity) hk₀_real_ge
      have h3 : (n : ℝ) / ((1 / 2 : ℝ) * (n : ℝ) ^ (1 / 10 : ℝ)) = 2 * (n :
        ℝ) ^ (9 / 10 : ℝ) := by
        have hsplit : (n : ℝ) = (n : ℝ) ^ (9 / 10 : ℝ) * (n : ℝ) ^ (1 / 10 : ℝ) := by
          rw [hrpow_combine]
          norm_num
        conv_lhs => arg 1; rw [hsplit]
        have hr10_ne : (n : ℝ) ^ (1 / 10 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hn_pos _).ne'
        field_simp [hr10_ne]
      linarith only [h1, h2, h3]
    have hterm1 : ((T + 1 : ℕ) : ℝ) * ((n / k₀ : ℕ) : ℝ) ≤ (n : ℝ) / L := by
      have hprod : ((T + 1 : ℕ) : ℝ) * ((n / k₀ : ℕ) : ℝ) ≤ 10 * L * (n :
        ℝ) ^ (9 / 10 : ℝ) := by
        have hT' : ((T + 1 : ℕ) : ℝ) ≤ 5 * L := by push_cast; exact hT_le
        calc ((T + 1 : ℕ) : ℝ) * ((n / k₀ : ℕ) : ℝ)
            ≤ (5 * L) * (2 * (n : ℝ) ^ (9 / 10 : ℝ)) :=
              mul_le_mul hT' hdiv1 (Nat.cast_nonneg _) (by positivity)
          _ = 10 * L * (n : ℝ) ^ (9 / 10 : ℝ) := by ring
      rw [le_div_iff₀ hL_pos]
      have h10 : (10 : ℝ) ≤ (n : ℝ) ^ (1 / 30 : ℝ) := by linarith only [hbig_rpow]
      have hmul : 10 * L ^ 2 * (n : ℝ) ^ (9 / 10 : ℝ) ≤
          (n : ℝ) ^ (1 / 30 : ℝ) * (n : ℝ) ^ (1 / 15 : ℝ) * (n : ℝ) ^ (9 / 10 : ℝ) := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul h10 hL_sq_le_rpow (sq_nonneg _) (by positivity))
          (Real.rpow_nonneg hn_pos.le _)
      have heq : (n : ℝ) ^ (1 / 30 : ℝ) * (n : ℝ) ^ (1 / 15 : ℝ) * (n : ℝ) ^ (9 / 10 :
        ℝ) = (n : ℝ) := by
        rw [hrpow_combine, hrpow_combine]
        norm_num
      calc ((T + 1 : ℕ) : ℝ) * ((n / k₀ : ℕ) : ℝ) * L
          ≤ (10 * L * (n : ℝ) ^ (9 / 10 : ℝ)) * L :=
            mul_le_mul_of_nonneg_right hprod hL_pos.le
        _ = 10 * L ^ 2 * (n : ℝ) ^ (9 / 10 : ℝ) := by ring
        _ ≤ (n : ℝ) := le_trans hmul heq.le
    have hterm2 : (Nat.floor ((n : ℝ) * Real.log 2 / (L / 20)) : ℝ) ≤ 20 * (n : ℝ) / L := by
      have hfl : (Nat.floor ((n : ℝ) * Real.log 2 / (L / 20)) : ℝ) ≤
        (n : ℝ) * Real.log 2 / (L / 20) :=
        Nat.floor_le (div_nonneg (mul_nonneg hn_pos.le (by linarith only [hlog2_lb]))
          (by linarith only [hL_pos]))
      have hle : (n : ℝ) * Real.log 2 / (L / 20) ≤ (n : ℝ) * 1 / (L / 20) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hlog2_ub hn_pos.le)
          (by linarith only [hL_pos])
      have heq : (n : ℝ) * 1 / (L / 20) = 20 * (n : ℝ) / L := by ring
      linarith only [hfl, hle, heq]
    calc (rCap n T k₀ : ℝ)
        = ((T + 1 : ℕ) : ℝ) * ((n / k₀ : ℕ) : ℝ) +
            (Nat.floor ((n : ℝ) * Real.log 2 / (L / 20)) : ℝ) := by
          unfold rCap
          push_cast
          rfl
      _ ≤ (n : ℝ) / L + 20 * (n : ℝ) / L := add_le_add hterm1 hterm2
      _ = 21 * (n : ℝ) / L := by ring
  have hskel_card : (Fintype.card (MultiscaleSkeleton n T (rCap n T k₀)) : ℝ) ≤
      Real.exp (24 * ((n : ℝ) ^ 2 / L)) :=
    large_n_skel_card_le hn_ge hL_rpow hbig_rpow hL_pos hn_real hn_pos hlog2_ub hT_le
      hn_sq_eq hrpow_combine hL2_le_n hRcap_le
  have hdual_any : ∀ t : ℕ, t ≤ T →
      dualBound n k₀ (wThresh n t) (dyadicR t) ≤ Real.exp ((n : ℝ) ^ (3 / 5 : ℝ)) :=
    large_n_dual_any hn2 hL_ge hL_rpow hbig_rpow hL_pos hn_real hn_pos hk₀_real_le
      hn_cube_eq hdyadic_ub hrpow_combine hL_sq_le_rpow hL2_le_n
  have hfiber_le : ∀ σ : MultiscaleSkeleton n T (rCap n T k₀),
      (∃ X, X ∈ codeRealizations n G ∧ multiscaleSkeleton hn2 hk₀_pos X = σ) →
      ({X | RowsInCode X ∧ X * Xᵀ = G ∧ multiscaleSkeleton hn2 hk₀_pos X =
        σ}.ncard : ℝ) ≤
        Real.exp ((2501 * C_aff + 1) * ((n : ℝ) ^ 2 / L)) := by
    intro σ hσ_ne
    have hfb := (realizations_ncard_le_large hn2 hk₀_pos G σ).2
    have hdet_σ := hdet_stage σ hσ_ne
    -- Split product of stageFactor into product of translateBound and product of dualBound
    have hprod_split : (∏ t : Fin T,
      (stageFactor n k₀ t.val) ^ (detCount σ t)) * (stageFactor n k₀ T) ^ n =
        ((∏ t : Fin T, (translateBound n (dyadicR t.val)) ^ (detCount σ t)) *
          (translateBound n (dyadicR T)) ^ n) *
        ((∏ t : Fin T, (dualBound n k₀ (wThresh n t.val) (dyadicR t.val)) ^ (detCount σ t)) *
          (dualBound n k₀ (wThresh n T) (dyadicR T)) ^ n) := by
      unfold stageFactor
      simp only [mul_pow, Finset.prod_mul_distrib]
      ring
    rw [hprod_split] at hfb
    have hdual_nn : ∀ m : ℕ, 0 ≤ dualBound n k₀ (wThresh n m) (dyadicR m) := by
      intro m
      dsimp only [dualBound]
      positivity
    have hdual_prod :
        (∏ t : Fin T, (dualBound n k₀ (wThresh n t.val) (dyadicR t.val)) ^ (detCount σ t)) *
          (dualBound n k₀ (wThresh n T) (dyadicR T)) ^ n ≤
        Real.exp ((n : ℝ) ^ 2 / L) := by
      have h1 : (∏ t : Fin T,
        (dualBound n k₀ (wThresh n t.val) (dyadicR t.val)) ^ (detCount σ t)) ≤
          ∏ t : Fin T, (Real.exp ((n : ℝ) ^ (3 / 5 : ℝ))) ^ (detCount σ t) := by
        refine Finset.prod_le_prod₀ (fun _ _ => pow_nonneg (hdual_nn _) _) (fun t _ => ?_)
        exact pow_le_pow_left₀ (hdual_nn _) (hdual_any t.val t.isLt.le) _
      have h2 : (dualBound n k₀ (wThresh n T) (dyadicR T)) ^ n ≤
          (Real.exp ((n : ℝ) ^ (3 / 5 : ℝ))) ^ n :=
        pow_le_pow_left₀ (hdual_nn T) (hdual_any T le_rfl) n
      have hprod_e : (∏ t : Fin T, (Real.exp ((n : ℝ) ^ (3 / 5 : ℝ))) ^ (detCount σ t)) *
          (Real.exp ((n : ℝ) ^ (3 / 5 : ℝ))) ^ n =
          Real.exp (((∑ t : Fin T, detCount σ t) + n : ℕ) * (n : ℝ) ^ (3 / 5 : ℝ)) := by
        simp only [← Real.exp_nat_mul]
        rw [← Real.exp_sum, ← Real.exp_add]
        congr 1
        rw [← Finset.sum_mul]
        push_cast
        ring
      have hmul_e : (∏ t : Fin T,
        (dualBound n k₀ (wThresh n t.val) (dyadicR t.val)) ^ (detCount σ t)) *
          (dualBound n k₀ (wThresh n T) (dyadicR T)) ^ n ≤
          Real.exp (((∑ t : Fin T, detCount σ t) + n : ℕ) * (n : ℝ) ^ (3 / 5 : ℝ)) :=
        hprod_e ▸ mul_le_mul h1 h2 (pow_nonneg (hdual_nn T) n) (Finset.prod_nonneg (fun _ _ => by
          positivity))
      refine le_trans hmul_e (Real.exp_le_exp.mpr ?_)
      have hsum_n : (((∑ t : Fin T, detCount σ t) + n : ℕ) : ℝ) ≤ 2 * (n : ℝ) := by
        have hs : (∑ t : Fin T, detCount σ t : ℝ) ≤ (n : ℝ) := by exact_mod_cast hdet_σ.2
        push_cast
        linarith only [hs]
      have hle_2n : ((∑ t : Fin T, detCount σ t) + n : ℕ) * (n : ℝ) ^ (3 / 5 : ℝ) ≤
          2 * (n : ℝ) * (n : ℝ) ^ (3 / 5 : ℝ) :=
        mul_le_mul_of_nonneg_right hsum_n (Real.rpow_nonneg hn_pos.le _)
      rw [le_div_iff₀ hL_pos]
      have h2L : 2 * L ≤ (n : ℝ) ^ (2 / 5 : ℝ) := by
        have h2' : (2 : ℝ) ≤ (n : ℝ) ^ (1 / 30 : ℝ) := by linarith only [hbig_rpow]
        have h1' : 2 * L ≤ (n : ℝ) ^ (1 / 30 : ℝ) * (n : ℝ) ^ (1 / 30 : ℝ) :=
          mul_le_mul h2' hL_rpow hL_pos.le (by positivity)
        have heq : (n : ℝ) ^ (1 / 30 : ℝ) * (n : ℝ) ^ (1 / 30 : ℝ) =
          (n : ℝ) ^ (1 / 15 : ℝ) := by
          rw [hrpow_combine]; norm_num
        have h3 : (n : ℝ) ^ (1 / 15 : ℝ) ≤ (n : ℝ) ^ (2 / 5 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith only [hn_real]) (by norm_num)
        linarith only [h1', heq, h3]
      have hmul_fin : 2 * (n : ℝ) * (n : ℝ) ^ (3 / 5 : ℝ) * L ≤ (n : ℝ) ^ 2 := by
        calc 2 * (n : ℝ) * (n : ℝ) ^ (3 / 5 : ℝ) * L
            = (2 * L) * ((n : ℝ) * (n : ℝ) ^ (3 / 5 : ℝ)) := by ring
          _ ≤ (n : ℝ) ^ (2 / 5 : ℝ) * ((n : ℝ) * (n : ℝ) ^ (3 / 5 : ℝ)) :=
              mul_le_mul_of_nonneg_right h2L (by positivity)
          _ = (n : ℝ) * ((n : ℝ) ^ (2 / 5 : ℝ) * (n : ℝ) ^ (3 / 5 : ℝ)) := by ring
          _ = (n : ℝ) * (n : ℝ) := by
              rw [hrpow_combine]; norm_num
          _ = (n : ℝ) ^ 2 := by ring
      have hmul_L := mul_le_mul_of_nonneg_right hle_2n hL_pos.le
      linarith only [hmul_L, hmul_fin]
    have haff_prod :
        (∏ t : Fin T,
          (translateBound n (dyadicR t.val)) ^ (detCount σ t)) * (translateBound n (dyadicR T)) ^
          n ≤
        Real.exp (2501 * C_aff * ((n : ℝ) ^ 2 / L)) := by
      have hlog3 : Real.log 3 ≤ 2 := by
        have h3lt : (3 : ℝ) ≤ Real.exp 2 := by
          have := Real.add_one_le_exp (2 : ℝ)
          linarith only [this]
        calc Real.log 3 ≤ Real.log (Real.exp 2) := Real.log_le_log (by norm_num) h3lt
          _ = 2 := Real.log_exp 2
      have htranslate_exp (stage count : ℕ) :
          (translateBound n (dyadicR stage)) ^ count =
            Real.exp ((count : ℝ) *
              (C_aff * ((n : ℝ) / dyadicR stage) * Real.log (3 * dyadicR stage))) := by
        unfold translateBound
        rw [← Real.exp_nat_mul]
        congr 1
        dsimp only [C_aff]
        ring
      have hprod_eq : (∏ t : Fin T, (translateBound n (dyadicR t.val)) ^ (detCount σ t)) *
          (translateBound n (dyadicR T)) ^ n =
          Real.exp ((∑ t : Fin T, (detCount σ t : ℝ) *
              (C_aff * ((n : ℝ) / dyadicR t.val) * Real.log (3 * dyadicR t.val))) +
            (n : ℝ) * (C_aff * ((n : ℝ) / dyadicR T) * Real.log (3 * dyadicR T))) := by
        calc (∏ t : Fin T, (translateBound n (dyadicR t.val)) ^ (detCount σ t)) *
              (translateBound n (dyadicR T)) ^ n
            = (∏ t : Fin T, Real.exp ((detCount σ t : ℝ) *
                (C_aff * ((n : ℝ) / dyadicR t.val) * Real.log (3 * dyadicR t.val)))) *
              Real.exp ((n : ℝ) * (C_aff * ((n : ℝ) / dyadicR T) * Real.log (3 * dyadicR T))) :=
                by
              refine congrArg₂ (· * ·) (Finset.prod_congr rfl (fun t _ =>
                htranslate_exp t.val (detCount σ t))) (htranslate_exp T n)
          _ = Real.exp (∑ t : Fin T, (detCount σ t : ℝ) *
                (C_aff * ((n : ℝ) / dyadicR t.val) * Real.log (3 * dyadicR t.val))) *
              Real.exp ((n : ℝ) * (C_aff * ((n : ℝ) / dyadicR T) * Real.log (3 * dyadicR T))) :=
                by
              rw [Real.exp_sum]
          _ = _ := by rw [← Real.exp_add]
      rw [hprod_eq]
      apply Real.exp_le_exp.mpr
      have hC_nn : 0 ≤ C_aff := by dsimp only [C_aff]; positivity
      have hsum_le : (∑ t : Fin T, (detCount σ t : ℝ) *
            (C_aff * ((n : ℝ) / dyadicR t.val) * Real.log (3 * dyadicR t.val))) ≤
          2500 * C_aff * ((n : ℝ) ^ 2 / L) := by
        have hterm_le : ∀ t : Fin T,
            (detCount σ t : ℝ) *
              (C_aff * ((n : ℝ) / dyadicR t.val) * Real.log (3 * dyadicR t.val)) ≤
            (100 * C_aff * ((n : ℝ) ^ 2 / L)) *
              (((t.val : ℝ) + 3) * (Real.sqrt 2)⁻¹ ^ (t.val + 1)) := by
          intro t
          have hR_pos : 0 < dyadicR t.val := by unfold dyadicR; positivity
          have hlog3R : Real.log (3 * dyadicR t.val) ≤ (t.val : ℝ) + 3 := by
            unfold dyadicR
            rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
            push_cast
            have hm := mul_le_mul_of_nonneg_left hlog2_ub (by positivity : 0 ≤ (t.val : ℝ) + 1)
            linarith only [hlog3, hm]
          have hdet_t := hdet_σ.1 t
          have hfac_nn : 0 ≤ C_aff * ((n : ℝ) / dyadicR t.val) :=
            mul_nonneg hC_nn (div_nonneg hn_pos.le hR_pos.le)
          have hlog3R_nn : 0 ≤ Real.log (3 * dyadicR t.val) := by
            apply Real.log_nonneg
            have h1 : (1 : ℝ) ≤ dyadicR t.val := by
              unfold dyadicR
              exact one_le_pow₀ (by norm_num)
            linarith only [h1]
          have h1 : (detCount σ t : ℝ) *
              (C_aff * ((n : ℝ) / dyadicR t.val) * Real.log (3 * dyadicR t.val)) ≤
              (100 * ((n : ℝ) * Real.log 2 / L) * (Real.sqrt 2) ^ (t.val + 1)) *
                (C_aff * ((n : ℝ) / dyadicR t.val) * ((t.val : ℝ) + 3)) := by
            refine mul_le_mul hdet_t (mul_le_mul_of_nonneg_left hlog3R hfac_nn)
              (mul_nonneg hfac_nn hlog3R_nn) ?_
            exact mul_nonneg (mul_nonneg (by norm_num)
              (div_nonneg (mul_nonneg hn_pos.le (by linarith only [hlog2_lb])) hL_pos.le))
              (pow_nonneg (Real.sqrt_nonneg 2) _)
          have hsqrt2_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
          have hsq2_eq : (Real.sqrt 2) ^ (t.val + 1) / dyadicR t.val =
              (Real.sqrt 2)⁻¹ ^ (t.val + 1) := by
            unfold dyadicR
            have h2sq : (2 : ℝ) = Real.sqrt 2 * Real.sqrt 2 :=
              (Real.mul_self_sqrt (by norm_num)).symm
            rw [inv_pow, div_eq_mul_inv]
            conv_lhs => rhs; rw [h2sq, mul_pow, mul_inv]
            rw [← mul_assoc, mul_inv_cancel₀ (pow_ne_zero (t.val + 1) hsqrt2_ne), one_mul]
          have heq_rhs : (100 * ((n : ℝ) * Real.log 2 / L) * (Real.sqrt 2) ^ (t.val + 1)) *
              (C_aff * ((n : ℝ) / dyadicR t.val) * ((t.val : ℝ) + 3)) =
              (100 * Real.log 2 * C_aff * ((n : ℝ) ^ 2 / L)) *
                (((t.val : ℝ) + 3) * (Real.sqrt 2)⁻¹ ^ (t.val + 1)) := by
            calc (100 * ((n : ℝ) * Real.log 2 / L) * (Real.sqrt 2) ^ (t.val + 1)) *
                  (C_aff * ((n : ℝ) / dyadicR t.val) * ((t.val : ℝ) + 3))
                = (100 * Real.log 2 * C_aff * ((n : ℝ) ^ 2 / L)) *
                    (((t.val : ℝ) + 3) * ((Real.sqrt 2) ^ (t.val + 1) / dyadicR t.val)) := by ring
              _ = (100 * Real.log 2 * C_aff * ((n : ℝ) ^ 2 / L)) *
                    (((t.val : ℝ) + 3) * (Real.sqrt 2)⁻¹ ^ (t.val + 1)) := by rw [hsq2_eq]
          have hlog2_le : (100 * Real.log 2 * C_aff * ((n : ℝ) ^ 2 / L)) *
              (((t.val : ℝ) + 3) * (Real.sqrt 2)⁻¹ ^ (t.val + 1)) ≤
              (100 * C_aff * ((n : ℝ) ^ 2 / L)) *
                (((t.val : ℝ) + 3) * (Real.sqrt 2)⁻¹ ^ (t.val + 1)) := by
            have hwt_nn : 0 ≤ ((t.val : ℝ) + 3) * (Real.sqrt 2)⁻¹ ^ (t.val + 1) :=
              mul_nonneg (add_nonneg (Nat.cast_nonneg _) (by norm_num))
                (pow_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg 2)) _)
            have h100 : 100 * Real.log 2 ≤ 100 := by linarith only [hlog2_ub]
            refine mul_le_mul_of_nonneg_right ?_ hwt_nn
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h100 hC_nn)
              (div_nonneg (sq_nonneg _) hL_pos.le)
          linarith only [h1, heq_rhs, hlog2_le]
        calc (∑ t : Fin T, (detCount σ t : ℝ) *
              (C_aff * ((n : ℝ) / dyadicR t.val) * Real.log (3 * dyadicR t.val)))
            ≤ ∑ t : Fin T, (100 * C_aff * ((n : ℝ) ^ 2 / L)) *
                (((t.val : ℝ) + 3) * (Real.sqrt 2)⁻¹ ^ (t.val + 1)) :=
              Finset.sum_le_sum (fun t _ => hterm_le t)
          _ = (100 * C_aff * ((n : ℝ) ^ 2 / L)) *
                ∑ t ∈ Finset.range T, ((t : ℝ) + 3) * (Real.sqrt 2)⁻¹ ^ (t + 1) := by
              rw [← Finset.mul_sum, Fin.sum_univ_eq_sum_range (fun m : ℕ =>
                ((m : ℝ) + 3) * (Real.sqrt 2)⁻¹ ^ (m + 1))]
          _ ≤ (100 * C_aff * ((n : ℝ) ^ 2 / L)) * 25 := by
              refine mul_le_mul_of_nonneg_left (weighted_geom_sum_le T) ?_
              exact mul_nonneg (mul_nonneg (by norm_num) hC_nn) (div_nonneg (sq_nonneg _) hL_pos.le)
          _ = 2500 * C_aff * ((n : ℝ) ^ 2 / L) := by ring
      have hfinal_le : (n : ℝ) * (C_aff * ((n : ℝ) / dyadicR T) * Real.log (3 * dyadicR T)) ≤
          C_aff * ((n : ℝ) ^ 2 / L) := by
        have hlog3RT : Real.log (3 * dyadicR T) ≤ L := by
          have h12 : 3 * dyadicR T ≤ 12 * L ^ 2 := by linarith only [hdyadic_ub]
          have h1 : Real.log (3 * dyadicR T) ≤ Real.log (12 * L ^ 2) :=
            Real.log_le_log (by unfold dyadicR; positivity) h12
          have h2 : Real.log (12 * L ^ 2) = Real.log 12 + 2 * ℓ := by
            rw [Real.log_mul (by norm_num) (pow_ne_zero 2 hL_pos.ne'), Real.log_pow]
            push_cast
            rfl
          have hlog12 : Real.log 12 ≤ 4 := by
            have h12_lt : (12 : ℝ) ≤ Real.exp 4 := by
              have h1 : Real.exp 1 > 2 := by
                linarith only [Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)]
              have h2 : (2 : ℝ) ^ 4 ≤ (Real.exp 1) ^ 4 :=
                pow_le_pow_left₀ (by norm_num) h1.le 4
              rw [← Real.exp_nat_mul] at h2
              norm_num at h2
              linarith only [h2]
            calc Real.log 12 ≤ Real.log (Real.exp 4) := Real.log_le_log (by norm_num) h12_lt
              _ = 4 := Real.log_exp 4
          have hℓ_half' : 2 * ℓ ≤ L / 2 := hℓ_half
          have hL_ge' : 1000 ≤ L := hL_ge
          linarith only [h1, h2, hlog12, hℓ_half', hL_ge']
        have hdiv_R : Real.log (3 * dyadicR T) / dyadicR T ≤ 1 / L := by
          have hRT_pos : 0 < dyadicR T := by unfold dyadicR; positivity
          have hL_sq_le : L ^ 2 ≤ dyadicR T := by linarith only [hdyadic_lb, sq_nonneg L]
          rw [div_le_div_iff₀ hRT_pos hL_pos]
          calc Real.log (3 * dyadicR T) * L ≤ L * L :=
            mul_le_mul_of_nonneg_right hlog3RT hL_pos.le
            _ = L ^ 2 := by ring
            _ ≤ dyadicR T := hL_sq_le
            _ = 1 * dyadicR T := by ring
        calc (n : ℝ) * (C_aff * ((n : ℝ) / dyadicR T) * Real.log (3 * dyadicR T))
            = C_aff * (n : ℝ) ^ 2 * (Real.log (3 * dyadicR T) / dyadicR T) := by ring
          _ ≤ C_aff * (n : ℝ) ^ 2 * (1 / L) :=
              mul_le_mul_of_nonneg_left hdiv_R (mul_nonneg hC_nn (sq_nonneg _))
          _ = C_aff * ((n : ℝ) ^ 2 / L) := by ring
      linarith only [hsum_le, hfinal_le]
    have hdual_prod_nn : 0 ≤
        (∏ t : Fin T, dualBound n k₀ (wThresh n t.val) (dyadicR t.val) ^ detCount σ t) *
          dualBound n k₀ (wThresh n T) (dyadicR T) ^ n :=
      mul_nonneg (Finset.prod_nonneg (fun t _ => pow_nonneg (hdual_nn _) _))
        (pow_nonneg (hdual_nn _) _)
    have hmul_fib := mul_le_mul haff_prod hdual_prod hdual_prod_nn (Real.exp_pos _).le
    rw [← Real.exp_add] at hmul_fib
    have heq_exp : 2501 * C_aff * ((n : ℝ) ^ 2 / L) + (n : ℝ) ^ 2 / L =
        (2501 * C_aff + 1) * ((n : ℝ) ^ 2 / L) := by ring
    rw [heq_exp] at hmul_fib
    exact le_trans hfb hmul_fib
  -- Union over all skeletons
  let sameCode : MultiscaleSkeleton n T (rCap n T k₀) → Set (Matrix (Fin n) (Fin n) ℤ) :=
    fun σ =>
    {X | RowsInCode X ∧ X * Xᵀ = G ∧ multiscaleSkeleton hn2 hk₀_pos X = σ}
  have hcov : codeRealizations n G ⊆
      ⋃ σ : MultiscaleSkeleton n T (rCap n T k₀), sameCode σ := by
    intro X hX
    exact Set.mem_iUnion.mpr ⟨multiscaleSkeleton hn2 hk₀_pos X, ⟨hX.1, hX.2, rfl⟩⟩
  have hfin_f : ∀ σ, (sameCode σ).Finite := fun σ => (realizations_ncard_le_large hn2 hk₀_pos G σ).1
  have hsum_bound : (codeCount n G : ℝ) ≤
      (Fintype.card (MultiscaleSkeleton n T (rCap n T k₀)) : ℝ) *
        Real.exp ((2501 * C_aff + 1) * ((n : ℝ) ^ 2 / L)) := by
    rw [codeCount_eq_ncard]
    refine ncard_le_of_bounded_cover sameCode hcov (fun σ => ⟨hfin_f σ, ?_⟩)
    by_cases hne : (sameCode σ).Nonempty
    · obtain ⟨X, hX⟩ := hne
      exact hfiber_le σ ⟨X, ⟨hX.1, hX.2.1⟩, hX.2.2⟩
    · rw [Set.not_nonempty_iff_eq_empty.mp hne, Set.ncard_empty, Nat.cast_zero]
      positivity
  have hC_nn : 0 ≤ C_aff := by dsimp only [C_aff]; positivity
  have htotal_exp : (codeCount n G : ℝ) ≤
      Real.exp ((25 + 2501 * C_aff) * ((n : ℝ) ^ 2 / L)) := by
    have hmul := mul_le_mul_of_nonneg_right hskel_card
      (Real.exp_pos ((2501 * C_aff + 1) * ((n : ℝ) ^ 2 / L))).le
    rw [← Real.exp_add] at hmul
    have heq : 24 * ((n : ℝ) ^ 2 / L) + (2501 * C_aff + 1) * ((n : ℝ) ^ 2 / L) =
        (25 + 2501 * C_aff) * ((n : ℝ) ^ 2 / L) := by ring
    rw [heq] at hmul
    exact le_trans hsum_bound hmul
  have h2_eq : (2 : ℝ) ^ ((2 * (50 + 5002 * C_aff)) * (n : ℝ) ^ 2 / Real.log ((n : ℝ) + 2)) =
      Real.exp (((2 * (50 + 5002 * C_aff)) * (n : ℝ) ^ 2 / Real.log ((n : ℝ) + 2)) *
        Real.log 2) := by
    rw [Real.rpow_def_of_pos (by norm_num), mul_comm (Real.log 2)]
  refine le_trans htotal_exp (h2_eq ▸ Real.exp_le_exp.mpr ?_)
  have hlog_n2 : Real.log ((n : ℝ) + 2) ≤ 2 * L := by
    have hsq : (n : ℝ) + 2 ≤ (n : ℝ) ^ 2 := by nlinarith only [hn_real]
    calc Real.log ((n : ℝ) + 2) ≤ Real.log ((n : ℝ) ^ 2) :=
      Real.log_le_log (by linarith only [hn_real]) hsq
      _ = 2 * L := by rw [Real.log_pow, Nat.cast_ofNat]
  have hlog_n2_pos : 0 < Real.log ((n : ℝ) + 2) := Real.log_pos (by linarith only [hn_real])
  have hfrac_le : (n : ℝ) ^ 2 / L ≤ 2 * ((n : ℝ) ^ 2 / Real.log ((n : ℝ) + 2)) := by
    rw [div_le_iff₀ hL_pos]
    have h1 : (n : ℝ) ^ 2 ≤ (n : ℝ) ^ 2 / Real.log ((n : ℝ) + 2) * (2 * L) := by
      have hm := mul_le_mul_of_nonneg_left hlog_n2 (div_nonneg (sq_nonneg (n : ℝ)) hlog_n2_pos.le)
      rw [div_mul_cancel₀ _ hlog_n2_pos.ne'] at hm
      exact hm
    linarith only [h1]
  have hC_pos : 0 ≤ 25 + 2501 * C_aff := by linarith only [hC_nn]
  calc (25 + 2501 * C_aff) * ((n : ℝ) ^ 2 / L)
      ≤ (25 + 2501 * C_aff) * (2 * ((n : ℝ) ^ 2 / Real.log ((n : ℝ) + 2))) :=
        mul_le_mul_of_nonneg_left hfrac_le hC_pos
    _ = (50 + 5002 * C_aff) * ((n : ℝ) ^ 2 / Real.log ((n : ℝ) + 2)) := by ring
    _ = (2 * (50 + 5002 * C_aff)) * ((n : ℝ) ^ 2 / Real.log ((n : ℝ) + 2)) * (1 / 2) := by ring
    _ ≤ (2 * (50 + 5002 * C_aff)) * ((n : ℝ) ^ 2 / Real.log ((n : ℝ) + 2)) * Real.log 2 := by
        refine mul_le_mul_of_nonneg_left hlog2_lb.le ?_
        exact mul_nonneg (mul_nonneg (by norm_num) (by linarith only [hC_nn]))
          (div_nonneg (sq_nonneg _) hlog_n2_pos.le)
    _ = ((2 * (50 + 5002 * C_aff)) * (n : ℝ) ^ 2 / Real.log ((n : ℝ) + 2)) * Real.log 2 := by
      ring

/-- For large `n`, every `G` has at most `2^{K n² / log(n + 2)}` realizations with every
row in the row code; `K` does not depend on the code. -/
theorem codeCount_le_large :
    ∃ K : ℝ, 0 < K ∧ ∃ N₀ : ℕ, 4 ≤ N₀ ∧
      ∀ (n : ℕ) [RowCode n], N₀ ≤ n → ∀ G : Matrix (Fin n) (Fin n) ℤ,
        (codeCount n G : ℝ) ≤
          (2 : ℝ) ^ (K * (n : ℝ) ^ 2 / Real.log ((n : ℝ) + 2)) := by
  have hlog_tendsto : Filter.Tendsto (fun n : ℕ =>
    Real.log (n : ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hℓ_tendsto : Filter.Tendsto (fun n : ℕ => Real.log (Real.log (n : ℝ))) Filter.atTop
    Filter.atTop :=
    Real.tendsto_log_atTop.comp hlog_tendsto
  have hev_log30 : ∀ᶠ n : ℕ in Filter.atTop,
      Real.log (n : ℝ) ≤ (n : ℝ) ^ (1 / 30 : ℝ) := by
    simpa only [one_mul] using tendsto_natCast_atTop_atTop.eventually
      (CodeCountArithmetic.eventually_mul_log_le_rpow zero_lt_one (by norm_num : (0:ℝ) < 1 / 30))
  have hev_ℓ_half : ∀ᶠ n : ℕ in Filter.atTop,
      2 * Real.log (Real.log (n : ℝ)) ≤ Real.log (n : ℝ) / 2 := by
    filter_upwards [hlog_tendsto.eventually
      (CodeCountArithmetic.eventually_mul_log_le_rpow
        (by norm_num : (0 : ℝ) < 4) zero_lt_one)] with n hn
    rw [Real.rpow_one] at hn
    linarith only [hn]
  have hev_big_rpow : ∀ᶠ n : ℕ in Filter.atTop,
    (4 * 121 * 1089 : ℝ) ≤ (n : ℝ) ^ (1 / 30 : ℝ) :=
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 30)).comp
      tendsto_natCast_atTop_atTop).eventually
      (Filter.eventually_ge_atTop (4 * 121 * 1089 : ℝ))
  have hev_n : ∀ᶠ n : ℕ in Filter.atTop, 1000 ≤ n := Filter.eventually_ge_atTop 1000
  have hev_L : ∀ᶠ n : ℕ in Filter.atTop, 1000 ≤ Real.log (n : ℝ) :=
    hlog_tendsto.eventually (Filter.eventually_ge_atTop 1000)
  have hev_ℓ : ∀ᶠ n : ℕ in Filter.atTop, 1000 ≤ Real.log (Real.log (n : ℝ)) :=
    hℓ_tendsto.eventually (Filter.eventually_ge_atTop 1000)
  have hev_all := hev_n.and (hev_L.and
    (hev_ℓ.and (hev_ℓ_half.and (hev_log30.and hev_big_rpow))))
  rw [Filter.eventually_atTop] at hev_all
  rcases hev_all with ⟨N₁, hN₁⟩
  let N₀ := max 4 N₁
  let C_aff : ℝ := 1 + (10 + 128 * Real.pi / Real.log 2)
  let K : ℝ := 2 * (50 + 5002 * C_aff)
  have hK_pos : 0 < K := by
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    dsimp [K, C_aff]
    positivity
  refine ⟨K, hK_pos, N₀, le_max_left 4 N₁, ?_⟩
  intro n _ hn G
  rcases hN₁ n (le_trans (le_max_right 4 N₁) hn) with
    ⟨hn_ge, hL_ge, hℓ_ge, hℓ_half, hL_rpow, hbig_rpow⟩
  let T : ℕ := Nat.ceil (2 * Real.log (Real.log (n : ℝ)) / Real.log 2)
  let k₀ : ℕ := Nat.floor ((n : ℝ) ^ (1 / 10 : ℝ))
  have hn2 : 2 ≤ n := by omega
  have hk₀_pos : 1 ≤ k₀ := by
    have hn10 : (1 : ℝ) ≤ (n : ℝ) ^ (1 / 10 : ℝ) := by
      have h1 : (n : ℝ) ^ (0 : ℝ) ≤ (n : ℝ) ^ (1 / 10 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ n)) (by norm_num)
      simpa using h1
    dsimp [k₀]
    exact Nat.le_floor (by push_cast; exact hn10)
  refine large_n_arith_bound hn_ge hL_ge hℓ_ge hℓ_half hL_rpow hbig_rpow rfl rfl G
    hn2 hk₀_pos
    (fun σ ⟨X, hX, hσ⟩ => ⟨detCount_stage_le hn2 hk₀_pos hσ, sum_detCount_le σ⟩)

/-! ## Sign rows -/

/-- Sign rows, coded by their signs. -/
@[expose, instance_reducible]
def signRowCode (n : ℕ) : RowCode n where
  ok x := ∀ j, x j = 1 ∨ x j = -1
  encode := signVecToBool
  decode := boolToSignVec
  roundtrip _ h := boolToSignVec_signVecToBool h
  norm_le x h := (rowVec_norm_sq_of_sign x h).le

/-- For large `n`, every `G` has at most `2^{K n² / log(n + 2)}` sign realizations of size
`n × n`, with an absolute constant `K`. -/
theorem square_sign_realization_count_le_large :
    ∃ K : ℝ, 0 < K ∧ ∃ N₀ : ℕ, 4 ≤ N₀ ∧
      ∀ n : ℕ, N₀ ≤ n → ∀ G : Matrix (Fin n) (Fin n) ℤ,
        ((signRealizations n n G).ncard : ℝ) ≤
          (2 : ℝ) ^ (K * (n : ℝ) ^ 2 / Real.log ((n : ℝ) + 2)) := by
  obtain ⟨K, hK, N₀, hN₀, h⟩ := codeCount_le_large
  refine ⟨K, hK, N₀, hN₀, fun n hn G => ?_⟩
  let := signRowCode n
  have hset : signRealizations n n G = codeRealizations n G := by
    ext X
    exact and_comm
  rw [hset]
  exact h n hn G

end MultiscaleCounting

end HadamardCount.Multiscale
