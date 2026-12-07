/-
Copyright (c) 2026 Benedek Blackthorn. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benedek Blackthorn
-/
module

public import HadamardCount.Counting.Multiscale.PotentialRise
import HadamardCount.Counting.Multiscale.StableLatticeDeterminants
import HadamardCount.Counting.SingleScale.CodeCount

/-!
# The stages of the greedy rule at dyadic scales

Steps 3 and 4 of the proof of Theorem 3.1. Under the rank and covolume hypotheses,
`exists_catalogue_span_vectors` gives short vectors in the catalogue sublattice.
Their number equals the sublattice rank, and they are linearly independent over `ℝ`.
`multiscaleStages` runs the greedy rule at the dyadic scales `R_j` with thresholds `w_j`
and records each anchor index and its type, rank jump or determinant jump.
For `n ≥ 2` and `k₀ ≥ 1`, `anchorRows_length_le_rCap` bounds the number of anchors
recorded in full by `rCap`. These are the stage `0` anchors and the rank jumps.
`MultiscaleSkeleton` holds the stage lengths, the anchor indices with their types,
and the rows recorded in full as bit vectors.
-/

public section

namespace HadamardCount.Multiscale

open Module Real Matrix
open ReverseMinkowski
open Submission.QuotientLattice
open SingleScale
open scoped Real BigOperators InnerProductSpace RealInnerProductSpace

section MultiscaleStages

/-! ## Vectors in sublattices of small rank and covolume -/

/-- Let `M ≤ A` be discrete of rank `d ∈ (0, k₀)` and covolume at most `exp w`. If every discrete
sublattice of `A` has covolume at least `1`, then `M` contains `d` vectors independent over `ℝ`,
  each of norm at most `33 exp w √k₀`. -/
theorem exists_catalogue_span_vectors {n : ℕ}
    (A : Submodule ℤ (EuclideanSpace ℝ (Fin n)))
    (hstab : ∀ A' (_hA' : A' ≤ A) [DiscreteTopology A'], determinant A' ≥ 1)
    {k₀ : ℕ} {w : ℝ}
    (M : Submodule ℤ (EuclideanSpace ℝ (Fin n))) [DiscreteTopology M]
    (hM : M ≤ A) (hd_pos : 0 < Module.finrank ℤ M) (hrkM : Module.finrank ℤ M < k₀)
    (hdetM : determinant M ≤ Real.exp w) :
    ∃ u : Fin (Module.finrank ℤ M) → EuclideanSpace ℝ (Fin n),
      (∀ j, u j ∈ M) ∧ LinearIndependent ℝ u ∧
        ∀ j, ‖u j‖ ≤ 33 * Real.exp w * Real.sqrt (k₀ : ℝ) := by
  rcases exists_independent_short_vectors M hd_pos
      (fun M' hM' _ => hstab M' (le_trans hM' hM)) with ⟨u, huM, hu_li, hu_bd⟩
  refine ⟨u, huM, hu_li, fun j => le_trans (hu_bd j) ?_⟩
  have h33 : 0 ≤ 33 * determinant M := by
    linarith [Submission.Uncrossing.det_pos (L := M)]
  exact le_trans (mul_le_mul_of_nonneg_left
      (Real.sqrt_le_sqrt (by exact_mod_cast hrkM.le)) h33)
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdetM (by norm_num))
      (Real.sqrt_nonneg _))

/-! ## The stages of the greedy rule -/

/-- One step of the greedy rule at scale `R` with thresholds `w` and `k₀`: the least row
index whose rank drop is at least `k₀` or whose potential rise exceeds `w`, with its
type (`true` for a rank jump), if there is one. -/
@[expose]
noncomputable def stageStep {n : ℕ} (R w : ℝ) (hR : 1 < R) (k₀ : ℕ)
    (X : Matrix (Fin n) (Fin n) ℤ) (idxs : List (Fin n)) : Option (Fin n × Bool) := by
  classical
  let anchors := idxs.map (fun i j => X i j)
  let L := anchorLattice anchors
  let good : Finset (Fin n) := Finset.univ.filter (fun i =>
    k₀ ≤ rankDrop R L (fun j => X i j) ∨ w < potentialRise R L (fun j => X i j) hR (L_W_le_ZVec _))
  exact if h : good.Nonempty then
    let i := good.min' h
    some (i, decide (k₀ ≤ rankDrop R L (fun j => X i j)))
  else none

/-- The anchor indices and types after `m` steps of one stage, starting from
`(initIdxs, initBits)`. -/
@[expose]
noncomputable def greedyStageAux {n : ℕ} (R w : ℝ) (hR : 1 < R) (k₀ : ℕ)
    (X : Matrix (Fin n) (Fin n) ℤ) (initIdxs : List (Fin n)) (initBits : List Bool) :
    ℕ → List (Fin n) × List Bool
  | 0 => (initIdxs, initBits)
  | m + 1 =>
    let res := greedyStageAux R w hR k₀ X initIdxs initBits m
    match stageStep R w hR k₀ X res.1 with
    | none => res
    | some (i, b) => (res.1 ++ [i], res.2 ++ [b])

private theorem not_mem_of_stageStep_some {n : ℕ} {R w : ℝ} {k₀ : ℕ}
    (hR : 1 < R) (hk₀ : 1 ≤ k₀) (hw : 0 < w)
    (X : Matrix (Fin n) (Fin n) ℤ) (idxs : List (Fin n)) {i : Fin n} {b : Bool}
    (hstep : stageStep R w hR k₀ X idxs = some (i, b)) :
    i ∉ idxs := by
  classical
  unfold stageStep at hstep
  dsimp only at hstep
  split_ifs at hstep with hne
  simp only [Option.some.injEq, Prod.mk.injEq] at hstep
  have hmem_good := Finset.min'_mem _ hne
  rw [hstep.1, Finset.mem_filter] at hmem_good
  intro hi_in
  rcases List.mem_iff_getElem.1 hi_in with ⟨k, hk, hget⟩
  have hrow : rowVec (fun j => X i j) ∈ anchorSubspace (idxs.map (fun i j => X i j)) := by
    refine Submodule.subset_span ⟨⟨k, by simp [hk]⟩, ?_⟩
    simp [hget]
  have hL_eq : stepLattice (anchorLattice (idxs.map (fun i j => X i j))) (fun j => X i j) =
      anchorLattice (idxs.map (fun i j => X i j)) :=
    L_step_eq_self_of_mem _ _ hrow
  rcases hmem_good.2 with hrank | hpot
  · have hkr0 : rankDrop R (anchorLattice (idxs.map (fun i j => X i j))) (fun j => X i j) = 0 := by
      unfold rankDrop largestMinimizerRank
      rw [hL_eq, Nat.sub_self]
    omega
  · have hdr0 : potentialRise R (anchorLattice (idxs.map (fun i j => X i j)))
        (fun j => X i j) hR (L_W_le_ZVec _) = 0 := by
      have hpe := minPotential_eq_of_eq hR (le_trans (L_step_le _ _) (L_W_le_ZVec _))
        (L_W_le_ZVec _) hL_eq
      unfold potentialRise
      linarith
    linarith

theorem greedyStageAux_prefix_and_nodup {n : ℕ} {R w : ℝ} {k₀ : ℕ}
    (hR : 1 < R) (hk₀ : 1 ≤ k₀) (hw : 0 < w)
    (X : Matrix (Fin n) (Fin n) ℤ) (initIdxs : List (Fin n)) (initBits : List Bool)
    (hnd₀ : initIdxs.Nodup) (hlen₀ : initBits.length = initIdxs.length) :
    ∀ m : ℕ,
      let res := greedyStageAux R w hR k₀ X initIdxs initBits m
      (∃ extI extB : List _, res.1 = initIdxs ++ extI ∧ res.2 = initBits ++ extB ∧
          extI.length = extB.length) ∧
        res.1.Nodup ∧
        res.2.length = res.1.length ∧
        (stageStep R w hR k₀ X res.1 = none ∨ res.1.length = initIdxs.length + m)
  | 0 => by
    dsimp only [greedyStageAux]
    exact ⟨⟨[], [], by simp, by simp, rfl⟩, hnd₀, hlen₀, Or.inr (by simp)⟩
  | m + 1 => by
    have ih := greedyStageAux_prefix_and_nodup hR hk₀ hw X initIdxs initBits hnd₀ hlen₀ m
    rcases ih with ⟨⟨extI, extB, hI, hB, hEB⟩, hnd, hlen, hst⟩
    dsimp only [greedyStageAux]
    cases hstep : stageStep R w hR k₀ X (greedyStageAux R w hR k₀ X initIdxs initBits m).1 with
    | none =>
      refine ⟨⟨extI, extB, hI, hB, hEB⟩, hnd, hlen, Or.inl hstep⟩
    | some p =>
      rcases p with ⟨i, b⟩
      have hi_notin := not_mem_of_stageStep_some hR hk₀ hw X _ hstep
      have hnd' : ((greedyStageAux R w hR k₀ X initIdxs initBits m).1 ++ [i]).Nodup :=
        List.nodup_append.mpr ⟨hnd, List.nodup_singleton i,
          fun a ha b' hb' hEq => hi_notin (List.mem_singleton.mp hb' ▸ hEq ▸ ha)⟩
      have hlen' : ((greedyStageAux R w hR k₀ X initIdxs initBits m).2 ++ [b]).length =
          ((greedyStageAux R w hR k₀ X initIdxs initBits m).1 ++ [i]).length := by
        simp [hlen]
      have hst' : stageStep R w hR k₀ X
          ((greedyStageAux R w hR k₀ X initIdxs initBits m).1 ++ [i]) = none ∨
          ((greedyStageAux R w hR k₀ X initIdxs initBits m).1 ++ [i]).length =
            initIdxs.length + (m + 1) := by
        rcases hst with hnone | hm
        · rw [hstep] at hnone
          cases hnone
        · right
          simp [hm, Nat.add_assoc]
      refine ⟨⟨extI ++ [i], extB ++ [b], ?_, ?_, ?_⟩, hnd', hlen', hst'⟩
      · simp [hI, List.append_assoc]
      · simp [hB, List.append_assoc]
      · simp [hEB]

private theorem greedyStageAux_stopped {n : ℕ} {R w : ℝ} {k₀ : ℕ}
    (hR : 1 < R) (hk₀ : 1 ≤ k₀) (hw : 0 < w)
    (X : Matrix (Fin n) (Fin n) ℤ) (initIdxs : List (Fin n)) (initBits : List Bool)
    (hnd₀ : initIdxs.Nodup) (hlen₀ : initBits.length = initIdxs.length) :
    let res := greedyStageAux R w hR k₀ X initIdxs initBits n
    res.1.length ≤ n ∧ stageStep R w hR k₀ X res.1 = none := by
  have hprop := greedyStageAux_prefix_and_nodup hR hk₀ hw X initIdxs initBits hnd₀ hlen₀ n
  rcases hprop with ⟨_, hnd, _, hst⟩
  have hlen_le : (greedyStageAux R w hR k₀ X initIdxs initBits n).1.length ≤ n := by
    have hcard := List.toFinset_card_of_nodup hnd
    have hfin : (greedyStageAux R w hR k₀ X initIdxs initBits n).1.toFinset.card ≤
      Fintype.card (Fin n) :=
      Finset.card_le_univ _
    rw [Fintype.card_fin] at hfin
    exact hcard ▸ hfin
  refine ⟨hlen_le, ?_⟩
  rcases hst with hnone | hlen_eq
  · exact hnone
  · have h0 : initIdxs.length = 0 ∧ (greedyStageAux R w hR k₀ X initIdxs initBits n).1.length =
      n := by
      omega
    by_contra hne
    cases hstep : stageStep R w hR k₀ X (greedyStageAux R w hR k₀ X initIdxs initBits n).1 with
    | none => exact hne hstep
    | some p =>
      have hi_notin := not_mem_of_stageStep_some hR hk₀ hw X _ hstep
      have hcard : (greedyStageAux R w hR k₀ X initIdxs initBits n).1.toFinset.card = n := by
        rw [List.toFinset_card_of_nodup hnd, h0.2]
      have huniv : (greedyStageAux R w hR k₀ X initIdxs initBits n).1.toFinset = Finset.univ :=
        Finset.eq_univ_of_card _ (by simpa [Fintype.card_fin] using hcard)
      have hi_in : p.1 ∈ (greedyStageAux R w hR k₀ X initIdxs initBits n).1 := by
        rw [← List.mem_toFinset, huniv]
        exact Finset.mem_univ p.1
      exact hi_notin hi_in

theorem stageStep_none_spec {n : ℕ} {R w : ℝ} {k₀ : ℕ}
    (hR : 1 < R) (X : Matrix (Fin n) (Fin n) ℤ) (idxs : List (Fin n))
    (hnone : stageStep R w hR k₀ X idxs = none) (i : Fin n) :
    let L := anchorLattice (idxs.map (fun r j => X r j))
    rankDrop R L (fun j => X i j) < k₀ ∧
      potentialRise R L (fun j => X i j) hR (L_W_le_ZVec _) ≤ w := by
  classical
  unfold stageStep at hnone
  dsimp only at hnone
  split_ifs at hnone with hgood
  rw [Finset.not_nonempty_iff_eq_empty] at hgood
  have hi_not : i ∉ Finset.univ.filter (fun i =>
      k₀ ≤ rankDrop R (anchorLattice (idxs.map (fun r j => X r j))) (fun j => X i j) ∨
        w < potentialRise R (anchorLattice (idxs.map (fun r j => X r j)))
          (fun j => X i j) hR (L_W_le_ZVec _)) := by
    rw [hgood]
    exact Finset.notMem_empty i
  rw [Finset.mem_filter, not_and_or] at hi_not
  have hnot : ¬ (k₀ ≤ rankDrop R (anchorLattice (idxs.map (fun r j => X r j))) (fun j => X i j) ∨
      w < potentialRise R (anchorLattice (idxs.map (fun r j => X r j)))
        (fun j => X i j) hR (L_W_le_ZVec _)) := by
    rcases hi_not with h | h
    · exact False.elim (h (Finset.mem_univ i))
    · exact h
  rw [not_or, not_le, not_lt] at hnot
  exact hnot

theorem greedyStageAux_step_counts {n : ℕ} {R w : ℝ} {k₀ : ℕ}
    (hR : 1 < R) (hk₀ : 1 ≤ k₀) (hw : 0 < w)
    (X : Matrix (Fin n) (Fin n) ℤ) (initIdxs : List (Fin n)) (initBits : List Bool)
    (hnd₀ : initIdxs.Nodup) (hlen₀ : initBits.length = initIdxs.length) :
    ∀ m : ℕ,
      let res := greedyStageAux R w hR k₀ X initIdxs initBits m
      let extI := res.1.drop initIdxs.length
      let extB := res.2.drop initBits.length
      let rCnt := extB.count true
      let dCnt := extB.count false
      let L_init := anchorLattice (initIdxs.map (fun i j => X i j))
      let L_end := anchorLattice (res.1.map (fun i j => X i j))
      extI.length = extB.length ∧
      rCnt * k₀ + largestMinimizerRank R L_end ≤ largestMinimizerRank R L_init ∧
      (dCnt : ℝ) * w ≤
        minPotential R L_end hR (L_W_le_ZVec _) - minPotential R L_init hR (L_W_le_ZVec _) ∧
      (∀ k : Fin extI.length,
        let L_k := anchorLattice ((initIdxs ++ extI.take k.val).map (fun i j => X i j))
        (extB[k.val]! = true → k₀ ≤ rankDrop R L_k (fun j => X (extI[k]) j)) ∧
        (extB[k.val]! = false →
          w < potentialRise R L_k (fun j => X (extI[k]) j) hR (L_W_le_ZVec _)))
  | 0 => by
    dsimp only [greedyStageAux]
    refine ⟨by simp [List.drop_length], by simp [List.drop_length], by simp [List.drop_length],
      ?_⟩
    intro k
    exact Fin.elim0 (Fin.cast (by simp [List.drop_length]) k)
  | m + 1 => by
    have ih := greedyStageAux_step_counts hR hk₀ hw X initIdxs initBits hnd₀ hlen₀ m
    have hpref := greedyStageAux_prefix_and_nodup hR hk₀ hw X initIdxs initBits hnd₀ hlen₀ m
    rcases hpref with ⟨⟨extI, extB, hI, hB, hEB⟩, _, hlen, _⟩
    cases hstep : stageStep R w hR k₀ X (greedyStageAux R w hR k₀ X initIdxs initBits m).1 with
    | none =>
      have hres_eq : greedyStageAux R w hR k₀ X initIdxs initBits (m + 1) =
          greedyStageAux R w hR k₀ X initIdxs initBits m := by
        change (match stageStep R w hR k₀ X (greedyStageAux R w hR k₀ X initIdxs initBits m).1
          with
          | none => greedyStageAux R w hR k₀ X initIdxs initBits m
          | some (i, b) => ((greedyStageAux R w hR k₀ X initIdxs initBits m).1 ++ [i],
              (greedyStageAux R w hR k₀ X initIdxs initBits m).2 ++ [b])) = _
        rw [hstep]
      have hres1 : (greedyStageAux R w hR k₀ X initIdxs initBits (m + 1)).1 =
          (greedyStageAux R w hR k₀ X initIdxs initBits m).1 := congrArg Prod.fst hres_eq
      have hres2 : (greedyStageAux R w hR k₀ X initIdxs initBits (m + 1)).2 =
          (greedyStageAux R w hR k₀ X initIdxs initBits m).2 := congrArg Prod.snd hres_eq
      rcases ih with ⟨ih1, ih2, ih3, ih4⟩
      dsimp only at ih1 ih2 ih3 ih4 ⊢
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [hres1, hres2]; exact ih1
      · rw [hres1, hres2]; exact ih2
      · rw [hres1, hres2]; exact ih3
      · intro k
        have hdrop_eq : (greedyStageAux R w hR k₀ X initIdxs initBits (m + 1)).1.drop
          initIdxs.length =
            (greedyStageAux R w hR k₀ X initIdxs initBits m).1.drop initIdxs.length :=
          congrArg (fun l => l.drop initIdxs.length) hres1
        have hdropB_eq : (greedyStageAux R w hR k₀ X initIdxs initBits (m + 1)).2.drop
          initBits.length =
            (greedyStageAux R w hR k₀ X initIdxs initBits m).2.drop initBits.length :=
          congrArg (fun l => l.drop initBits.length) hres2
        have hk' : k.val < ((greedyStageAux R w hR k₀ X initIdxs initBits m).1.drop
          initIdxs.length).length := by
          rw [← hdrop_eq]; exact k.isLt
        have hstep_m := ih4 ⟨k.val, hk'⟩
        have hget_eq : ((greedyStageAux R w hR k₀ X initIdxs initBits (m + 1)).1.drop
          initIdxs.length)[k] =
            ((greedyStageAux R w hR k₀ X initIdxs initBits m).1.drop
              initIdxs.length)[k.val]'hk' := by
          apply Option.some.inj
          have hopt_drop : ((greedyStageAux R w hR k₀ X initIdxs initBits (m + 1)).1.drop
            initIdxs.length)[k.val]? =
              ((greedyStageAux R w hR k₀ X initIdxs initBits m).1.drop initIdxs.length)[k.val]? :=
            congrArg (fun l => l[k.val]?) hdrop_eq
          rw [Fin.getElem_fin, ← List.getElem?_eq_getElem k.isLt, hopt_drop,
            List.getElem?_eq_getElem hk']
        have htake_eq : ((greedyStageAux R w hR k₀ X initIdxs initBits (m + 1)).1.drop
          initIdxs.length).take k.val =
            ((greedyStageAux R w hR k₀ X initIdxs initBits m).1.drop initIdxs.length).take
              k.val :=
          congrArg (List.take k.val) hdrop_eq
        rw [Fin.getElem_fin] at hstep_m
        rw [hdropB_eq, htake_eq, hget_eq]
        exact hstep_m
    | some p =>
      rcases p with ⟨i, b⟩
      have hres_eq : greedyStageAux R w hR k₀ X initIdxs initBits (m + 1) =
          ((greedyStageAux R w hR k₀ X initIdxs initBits m).1 ++ [i],
           (greedyStageAux R w hR k₀ X initIdxs initBits m).2 ++ [b]) := by
        change (match stageStep R w hR k₀ X (greedyStageAux R w hR k₀ X initIdxs initBits m).1
          with
          | none => greedyStageAux R w hR k₀ X initIdxs initBits m
          | some (i', b') => ((greedyStageAux R w hR k₀ X initIdxs initBits m).1 ++ [i'],
              (greedyStageAux R w hR k₀ X initIdxs initBits m).2 ++ [b'])) = _
        rw [hstep]
      have hres1 : (greedyStageAux R w hR k₀ X initIdxs initBits (m + 1)).1 =
          (greedyStageAux R w hR k₀ X initIdxs initBits m).1 ++ [i] := congrArg Prod.fst hres_eq
      have hres2 : (greedyStageAux R w hR k₀ X initIdxs initBits (m + 1)).2 =
          (greedyStageAux R w hR k₀ X initIdxs initBits m).2 ++ [b] := congrArg Prod.snd hres_eq
      have hdropI : (greedyStageAux R w hR k₀ X initIdxs initBits m).1.drop initIdxs.length =
        extI := by
        rw [hI]
        simp
      have hdropB : (greedyStageAux R w hR k₀ X initIdxs initBits m).2.drop initBits.length =
        extB := by
        rw [hB]
        simp
      have hdropI' : (greedyStageAux R w hR k₀ X initIdxs initBits (m + 1)).1.drop
        initIdxs.length =
          extI ++ [i] := by
        rw [hres1, hI, List.append_assoc]
        simp
      have hdropB' : (greedyStageAux R w hR k₀ X initIdxs initBits (m + 1)).2.drop
        initBits.length =
          extB ++ [b] := by
        rw [hres2, hB, List.append_assoc]
        simp
      rcases ih with ⟨hlen_ext, hrk_ih, hpot_ih, hstep_ih⟩
      rw [hdropI] at hlen_ext
      rw [hdropB] at hlen_ext hrk_ih hpot_ih
      let res1 := (greedyStageAux R w hR k₀ X initIdxs initBits m).1
      let L_cur := anchorLattice (res1.map (fun r j => X r j))
      let L_next := anchorLattice ((res1 ++ [i]).map (fun r j => X r j))
      have hL_next : L_next = stepLattice L_cur (fun j => X i j) := by
        dsimp [L_next, L_cur]
        rw [List.map_append, List.map_singleton, SingleScale.L_W_append]
      have hi_good : (b = true ∧ k₀ ≤ rankDrop R L_cur (fun j => X i j)) ∨
          (b = false ∧ w < potentialRise R L_cur (fun j => X i j) hR (L_W_le_ZVec _)) := by
        have hs := hstep
        unfold stageStep at hs
        dsimp only at hs
        split_ifs at hs with hne
        simp only [Option.some.injEq, Prod.mk.injEq] at hs
        have hmem := Finset.min'_mem _ hne
        rw [hs.1, Finset.mem_filter] at hmem
        have hb_eq : b = decide (k₀ ≤ rankDrop R L_cur (fun j => X i j)) := by
          have hs2 := hs.2
          rw [hs.1] at hs2
          exact hs2.symm
        by_cases hrank : k₀ ≤ rankDrop R L_cur (fun j => X i j)
        · left
          refine ⟨?_, hrank⟩
          rw [hb_eq]
          exact decide_eq_true hrank
        · right
          refine ⟨?_, ?_⟩
          · rw [hb_eq]
            exact decide_eq_false hrank
          · rcases hmem.2 with h1 | h2
            · exact False.elim (hrank h1)
            · exact h2
      have hrk_mono : largestMinimizerRank R L_next ≤ largestMinimizerRank R L_cur := by
        rw [hL_next]
        exact largestMinimizerRank_step_le hR (L_W_le_ZVec _) _
      have hpot_nonneg : 0 ≤
        minPotential R L_next hR (L_W_le_ZVec _) - minPotential R L_cur hR (L_W_le_ZVec _) :=
        by
        have hdn := potentialRise_nonneg hR (L_W_le_ZVec (res1.map (fun r j => X r j)))
          (fun j => X i j)
        have hpe := minPotential_eq_of_eq hR (L_W_le_ZVec ((res1 ++ [i]).map (fun r j => X r j)))
          (le_trans (L_step_le _ _) (L_W_le_ZVec _)) hL_next
        unfold potentialRise at hdn
        linarith
      dsimp only
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [hdropI', hdropB']
        simp [hlen_ext]
      · rw [hdropB', hres1]
        rcases hi_good with ⟨rfl, hrk⟩ | ⟨rfl, _⟩
        · rw [List.count_append, List.count_singleton', ite_eq_left rfl]
          have hrk_step : k₀ + largestMinimizerRank R L_next ≤ largestMinimizerRank R L_cur := by
            have hk_le : largestMinimizerRank R L_next ≤ largestMinimizerRank R L_cur := hrk_mono
            have hk_def : rankDrop R L_cur (fun j => X i j) =
              largestMinimizerRank R L_cur - largestMinimizerRank R L_next := by
              unfold rankDrop
              rw [← hL_next]
            omega
          have hL_next_eq : largestMinimizerRank R
              (anchorLattice ((res1 ++ [i]).map (fun i j => X i j))) =
            largestMinimizerRank R L_next :=
            rfl
          have hL_cur_eq : largestMinimizerRank R (anchorLattice (res1.map (fun i j => X i j))) =
            largestMinimizerRank R L_cur := rfl
          have hmul : (extB.count true + 1) * k₀ = extB.count true * k₀ + k₀ := by ring
          rw [hL_next_eq]
          rw [hL_cur_eq] at hrk_ih
          omega
        · rw [List.count_append, List.count_singleton', ite_eq_right (by decide)]
          simp only [add_zero]
          exact le_trans (Nat.add_le_add_left hrk_mono _) hrk_ih
      · rw [hdropB', hres1]
        rcases hi_good with ⟨rfl, _⟩ | ⟨rfl, hpot⟩
        · rw [List.count_append, List.count_singleton', ite_eq_right (by decide)]
          simp only [Nat.add_zero]
          linarith
        · rw [List.count_append, List.count_singleton', ite_eq_left rfl]
          have hpot_step : w < minPotential R L_next hR (L_W_le_ZVec _) -
            minPotential R L_cur hR (L_W_le_ZVec _) :=
            by
            have hpe := minPotential_eq_of_eq hR
              (L_W_le_ZVec ((res1 ++ [i]).map (fun r j => X r j)))
              (le_trans (L_step_le _ _) (L_W_le_ZVec _)) hL_next
            unfold potentialRise at hpot
            linarith
          push_cast
          linarith
      · intro k
        have hlen_drop : ((greedyStageAux R w hR k₀ X initIdxs initBits (m + 1)).1.drop
          initIdxs.length).length =
            (extI ++ [i]).length := congrArg List.length hdropI'
        have hk_len : k.val < (extI ++ [i]).length := by rw [← hlen_drop]; exact k.isLt
        have hget_drop_eq :
            ((greedyStageAux R w hR k₀ X initIdxs initBits (m + 1)).1.drop initIdxs.length)[k] =
              (extI ++ [i])[k.val]'hk_len := by
          apply Option.some.inj
          have hopt_drop : ((greedyStageAux R w hR k₀ X initIdxs initBits (m + 1)).1.drop
            initIdxs.length)[k.val]? =
              (extI ++ [i])[k.val]? := congrArg (fun l => l[k.val]?) hdropI'
          rw [Fin.getElem_fin, ← List.getElem?_eq_getElem k.isLt, hopt_drop,
            List.getElem?_eq_getElem hk_len]
        have htake_drop_eq :
            ((greedyStageAux R w hR k₀ X initIdxs initBits (m + 1)).1.drop initIdxs.length).take
              k.val =
              (extI ++ [i]).take k.val := congrArg (List.take k.val) hdropI'
        rw [hdropB', htake_drop_eq, hget_drop_eq]
        by_cases hk_lt : k.val < extI.length
        · have hgetI : (extI ++ [i])[k.val]'hk_len = extI[k.val]'hk_lt :=
            List.getElem_append_left hk_lt
          have hgetB : (extB ++ [b])[k.val]! = extB[k.val]! := by
            have hk_ltB : k.val < extB.length := by omega
            simp [List.getElem!_eq_getElem?_getD, List.getElem?_append_left hk_ltB]
          have htake : (extI ++ [i]).take k.val = extI.take k.val :=
            List.take_append_of_le_length hk_lt.le
          have hk'_m : k.val < ((greedyStageAux R w hR k₀ X initIdxs initBits m).1.drop
            initIdxs.length).length := by
            rw [hdropI]; exact hk_lt
          have hsub := hstep_ih ⟨k.val, hk'_m⟩
          have hsub_get : ((greedyStageAux R w hR k₀ X initIdxs initBits m).1.drop
            initIdxs.length)[k.val]'hk'_m =
              extI[k.val]'hk_lt := by
            apply Option.some.inj
            have hopt_m : ((greedyStageAux R w hR k₀ X initIdxs initBits m).1.drop
              initIdxs.length)[k.val]? =
                extI[k.val]? := congrArg (fun l => l[k.val]?) hdropI
            rw [← List.getElem?_eq_getElem hk'_m, hopt_m, List.getElem?_eq_getElem hk_lt]
          have htake_m_eq :
              ((greedyStageAux R w hR k₀ X initIdxs initBits m).1.drop initIdxs.length).take
                k.val =
                extI.take k.val := congrArg (List.take k.val) hdropI
          dsimp only at hsub
          rw [Fin.getElem_fin] at hsub
          rw [hdropB, htake_m_eq, hsub_get] at hsub
          rw [hgetI, hgetB, htake]
          exact hsub
        · have hk_eq : k.val = extI.length := by
            have hlt := hk_len
            simp only [List.length_append, List.length_singleton] at hlt
            omega
          have hgetI : (extI ++ [i])[k.val]'hk_len = i := by
            rw [List.getElem_append_right (Nat.le_of_eq hk_eq.symm)]
            simp [hk_eq]
          have hgetB : (extB ++ [b])[k.val]! = b := by
            have hb_len : k.val = extB.length := by omega
            simp [hb_len]
          have htake : initIdxs ++ (extI ++ [i]).take k.val = res1 := by
            rw [hk_eq, List.take_append_of_le_length le_rfl, List.take_length, ← hI]
          rw [hgetI, hgetB, htake]
          constructor
          · intro hb_t
            rcases hi_good with ⟨_, h⟩ | ⟨rfl, _⟩
            · exact h
            · cases hb_t
          · intro hb_f
            rcases hi_good with ⟨rfl, _⟩ | ⟨_, h⟩
            · cases hb_f
            · exact h

/-- Stages `0, …, j` of the greedy rule, with scale `R_j` and threshold `w_j` at stage `j`:
the anchor indices in the order of their appends, their types (`true` for a rank
jump) and the stage lengths. -/
@[expose]
noncomputable def multiscaleStages (n k₀ : ℕ) (X : Matrix (Fin n) (Fin n) ℤ) :
    ℕ → List (Fin n) × List Bool × List ℕ
  | 0 =>
    let res := greedyStageAux (dyadicR 0) (wThresh n 0) (dyadicR_gt_one 0) k₀ X [] [] n
    (res.1, res.2, [res.1.length])
  | j + 1 =>
    let prev := multiscaleStages n k₀ X j
    let res := greedyStageAux (dyadicR (j + 1)) (wThresh n (j + 1))
      (dyadicR_gt_one (j + 1)) k₀ X prev.1 prev.2.1 n
    (res.1, res.2, prev.2.2 ++ [res.1.length - prev.1.length])

theorem list_take_sum_le : ∀ (l : List ℕ) (m : ℕ), (l.take m).sum ≤ l.sum
  | [], _ => by simp
  | _, 0 => by simp
  | x :: xs, m + 1 => by
    simp only [List.take_succ_cons, List.sum_cons]
    exact Nat.add_le_add_left (list_take_sum_le xs m) x

theorem multiscaleStages_invariants {n k₀ : ℕ} (hn : 2 ≤ n) (hk₀ : 1 ≤ k₀)
    (X : Matrix (Fin n) (Fin n) ℤ) :
    ∀ t : ℕ,
      let st := multiscaleStages n k₀ X t
      st.1.Nodup ∧
      st.1.length ≤ n ∧
      st.2.1.length = st.1.length ∧
      st.2.2.length = t + 1 ∧
      st.2.2.sum = st.1.length ∧
      stageStep (dyadicR t) (wThresh n t) (dyadicR_gt_one t) k₀ X st.1 = none ∧
      (∀ s : ℕ, s ≤ t →
        let prev := multiscaleStages n k₀ X s
        st.1.take (st.2.2.take (s + 1)).sum = prev.1 ∧
        st.2.1.take (st.2.2.take (s + 1)).sum = prev.2.1 ∧
        st.2.2.take (s + 1) = prev.2.2)
  | 0 => by
    have hw0 : 0 < wThresh n 0 := by
      have hlog : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
      linarith [wThresh_ge_log_div_twenty hn 0]
    have hpref := greedyStageAux_prefix_and_nodup (dyadicR_gt_one 0) hk₀ hw0 X [] []
      List.nodup_nil rfl n
    have hstop := greedyStageAux_stopped (dyadicR_gt_one 0) hk₀ hw0 X [] []
      List.nodup_nil rfl
    rcases hpref with ⟨_, hnd, hlen, _⟩
    rcases hstop with ⟨hle, hnone⟩
    refine ⟨hnd, hle, hlen, rfl, ?_, hnone, ?_⟩
    · simp [multiscaleStages]
    · intro s hs
      have hs0 : s = 0 := by omega
      subst hs0
      refine ⟨?_, ?_, ?_⟩ <;> simp [multiscaleStages, hlen]
  | t + 1 => by
    have ih := multiscaleStages_invariants hn hk₀ X t
    rcases ih with ⟨hnd_t, hle_t, hlen_t, hlen_lens, hsum_lens, _, hpref_t⟩
    have hwt1 : 0 < wThresh n (t + 1) := by
      have hlog : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
      linarith [wThresh_ge_log_div_twenty hn (t + 1)]
    let prev := multiscaleStages n k₀ X t
    have hpref := greedyStageAux_prefix_and_nodup (dyadicR_gt_one (t + 1)) hk₀ hwt1 X
      prev.1 prev.2.1 hnd_t hlen_t n
    have hstop := greedyStageAux_stopped (dyadicR_gt_one (t + 1)) hk₀ hwt1 X
      prev.1 prev.2.1 hnd_t hlen_t
    rcases hpref with ⟨⟨extI, extB, hI, hB, _⟩, hnd', hlen', _⟩
    rcases hstop with ⟨hle', hnone'⟩
    dsimp only [multiscaleStages]
    have hlen_ge : prev.1.length ≤ (greedyStageAux (dyadicR (t + 1)) (wThresh n (t + 1))
        (dyadicR_gt_one (t + 1)) k₀ X prev.1 prev.2.1 n).1.length := by
      rw [hI]
      simp
    have hsum_prev : prev.2.2.sum = prev.1.length := hsum_lens
    have hlen_prev_lens : prev.2.2.length = t + 1 := hlen_lens
    have hlen_prev_B : prev.2.1.length = prev.1.length := hlen_t
    refine ⟨hnd', hle', hlen', ?_, ?_, hnone', ?_⟩
    · rw [List.length_append, List.length_singleton]
      exact congrArg (· + 1) hlen_prev_lens
    · rw [List.sum_append, List.sum_singleton]
      change prev.2.2.sum + ((greedyStageAux (dyadicR (t + 1)) (wThresh n (t + 1))
        (dyadicR_gt_one (t + 1)) k₀ X prev.1 prev.2.1 n).1.length - prev.1.length) =
        (greedyStageAux (dyadicR (t + 1)) (wThresh n (t + 1))
          (dyadicR_gt_one (t + 1)) k₀ X prev.1 prev.2.1 n).1.length
      omega
    · intro s hs
      by_cases hst : s = t + 1
      · subst hst
        have hlen_take : (prev.2.2 ++ [(greedyStageAux (dyadicR (t + 1)) (wThresh n (t + 1))
              (dyadicR_gt_one (t + 1)) k₀ X prev.1 prev.2.1 n).1.length - prev.1.length]).length =
            t + 2 := by
          simp only [List.length_append, List.length_singleton]
          omega
        have hsum_all : ((prev.2.2 ++ [(greedyStageAux (dyadicR (t + 1)) (wThresh n (t + 1))
              (dyadicR_gt_one (t + 1)) k₀ X prev.1 prev.2.1 n).1.length - prev.1.length]).take
                (t + 2)).sum =
            (greedyStageAux (dyadicR (t + 1)) (wThresh n (t + 1))
              (dyadicR_gt_one (t + 1)) k₀ X prev.1 prev.2.1 n).1.length := by
          rw [← hlen_take, List.take_length, List.sum_append, List.sum_singleton]
          omega
        have htake_all : (prev.2.2 ++ [(greedyStageAux (dyadicR (t + 1)) (wThresh n (t + 1))
              (dyadicR_gt_one (t + 1)) k₀ X prev.1 prev.2.1 n).1.length -
                prev.1.length]).take (t + 2) =
            prev.2.2 ++ [(greedyStageAux (dyadicR (t + 1)) (wThresh n (t + 1))
              (dyadicR_gt_one (t + 1)) k₀ X prev.1 prev.2.1 n).1.length - prev.1.length] := by
          rw [← hlen_take, List.take_length]
        refine ⟨?_, ?_, htake_all⟩
        · rw [hsum_all, List.take_length]; rfl
        · rw [hsum_all, ← hlen', List.take_length]; rfl
      · have hs_le : s ≤ t := by omega
        have hlt_lens : s + 1 ≤ prev.2.2.length := by omega
        have htake_lens : (prev.2.2 ++ [(greedyStageAux (dyadicR (t + 1)) (wThresh n (t + 1))
              (dyadicR_gt_one (t + 1)) k₀ X prev.1 prev.2.1 n).1.length -
                prev.1.length]).take (s + 1) =
            prev.2.2.take (s + 1) :=
          List.take_append_of_le_length hlt_lens
        have hsum_le : (prev.2.2.take (s + 1)).sum ≤ prev.1.length := by
          rw [← hsum_prev]
          exact list_take_sum_le _ _
        have hsum_leB : (prev.2.2.take (s + 1)).sum ≤ prev.2.1.length := by omega
        rcases hpref_t s hs_le with ⟨hp1, hp2, hp3⟩
        refine ⟨?_, ?_, ?_⟩
        · rw [htake_lens, hI, List.take_append_of_le_length hsum_le]
          exact hp1
        · rw [htake_lens, hB, List.take_append_of_le_length hsum_leB]
          exact hp2
        · rw [htake_lens]
          exact hp3

/-- The skeleton of a code: the stage lengths, the anchor indices with their types
(`true` for a rank jump), and at most `R_cap` rows recorded in full, each by its
`n`-bit row code. -/
abbrev MultiscaleSkeleton (n T R_cap : ℕ) :=
  (Fin (T + 1) → Fin (n + 1)) ×
  (Σ s : Fin (n + 1), (Fin s.val → Fin n) × (Fin s.val → Bool)) ×
  (Σ r : Fin (R_cap + 1), Fin r.val → (Fin n → Bool))

theorem card_multiscaleSkeleton {n T R_cap : ℕ} (hn : 1 ≤ n) :
    (Fintype.card (MultiscaleSkeleton n T R_cap) : ℝ) ≤
      ((n : ℝ) + 1) ^ (T + 1) * ((n : ℝ) + 1) * (2 * (n : ℝ)) ^ n *
        ((R_cap : ℝ) + 1) * (2 : ℝ) ^ (n * R_cap) := by
  rw [Fintype.card_prod, Fintype.card_prod]
  have h1 : Fintype.card (Fin (T + 1) → Fin (n + 1)) = (n + 1) ^ (T + 1) := by
    simp [Fintype.card_fin]
  have h2 : Fintype.card (Σ s : Fin (n + 1), (Fin s.val → Fin n) × (Fin s.val → Bool)) =
      ∑ s : Fin (n + 1), (2 * n) ^ s.val := by
    rw [Fintype.card_sigma]
    refine Finset.sum_congr rfl (fun s _ => ?_)
    simp [Fintype.card_fin, ← mul_pow, mul_comm n 2]
  have h3 : Fintype.card (Σ r : Fin (R_cap + 1), Fin r.val → (Fin n → Bool)) =
      ∑ r : Fin (R_cap + 1), (2 ^ n) ^ r.val := by
    rw [Fintype.card_sigma]
    refine Finset.sum_congr rfl (fun r _ => ?_)
    simp [Fintype.card_fin]
  rw [h1, h2, h3]
  push_cast
  have hbase2 : (1 : ℝ) ≤ 2 * (n : ℝ) := by
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hsum2 : (∑ s : Fin (n + 1), (2 * (n : ℝ)) ^ s.val) ≤
      ((n : ℝ) + 1) * (2 * (n : ℝ)) ^ n := by
    calc
      (∑ s : Fin (n + 1), (2 * (n : ℝ)) ^ s.val) ≤ ∑ _s : Fin (n + 1),
        (2 * (n : ℝ)) ^ n := by
        refine Finset.sum_le_sum (fun s _ => pow_le_pow_right₀ hbase2 (Nat.le_of_lt_succ s.isLt))
      _ = ((n : ℝ) + 1) * (2 * (n : ℝ)) ^ n := by
        simp [Finset.sum_const, Fintype.card_fin]
  have hbase3 : (1 : ℝ) ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num)
  have hsum3 : (∑ r : Fin (R_cap + 1), ((2 : ℝ) ^ n) ^ r.val) ≤
      ((R_cap : ℝ) + 1) * (2 : ℝ) ^ (n * R_cap) := by
    calc
      (∑ r : Fin (R_cap + 1), ((2 : ℝ) ^ n) ^ r.val) ≤ ∑ _r : Fin (R_cap + 1),
        ((2 : ℝ) ^ n) ^ R_cap := by
        refine Finset.sum_le_sum (fun r _ => pow_le_pow_right₀ hbase3 (Nat.le_of_lt_succ r.isLt))
      _ = ((R_cap : ℝ) + 1) * (2 : ℝ) ^ (n * R_cap) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← pow_mul]
        push_cast
        rfl
  have hpos1 : (0 : ℝ) ≤ ((n : ℝ) + 1) ^ (T + 1) := by positivity
  have hpos2 : (0 : ℝ) ≤ ((n : ℝ) + 1) * (2 * (n : ℝ)) ^ n := by positivity
  have hmul := mul_le_mul (mul_le_mul_of_nonneg_left hsum2 hpos1) hsum3 (by positivity)
    (by positivity)
  linarith [le_of_eq (by ring :
    ((n : ℝ) + 1) ^ (T + 1) * (((n : ℝ) + 1) * (2 * (n : ℝ)) ^ n) *
        (((R_cap : ℝ) + 1) * (2 : ℝ) ^ (n * R_cap)) =
      ((n : ℝ) + 1) ^ (T + 1) * ((n : ℝ) + 1) * (2 * (n : ℝ)) ^ n *
        ((R_cap : ℝ) + 1) * (2 : ℝ) ^ (n * R_cap))]

/-- For `n ≥ 2` and `k₀ ≥ 1`, the cap `(T + 1) (n / k₀) + ⌊n log 2 / (log n / 20)⌋` bounds the
number of anchors recorded in full through stage `T` (stage `0` anchors and rank jumps). -/
@[expose]
noncomputable def rCap (n T k₀ : ℕ) : ℕ :=
  (T + 1) * (n / k₀) + Nat.floor ((n : ℝ) * Real.log 2 / (Real.log (n : ℝ) / 20))

theorem anchorRows_length_le_rCap {n T k₀ : ℕ} (hn : 2 ≤ n) (hk₀ : 1 ≤ k₀)
    (X : Matrix (Fin n) (Fin n) ℤ) :
    let st := multiscaleStages n k₀ X T
    let len0 := st.2.2[0]'(by
      have hinv := multiscaleStages_invariants hn hk₀ X T
      exact hinv.2.2.2.1 ▸ Nat.zero_lt_succ T)
    let anchorIdxs := (List.range st.1.length).filter (fun k => decide (k < len0) ∨ st.2.1[k]!)
    anchorIdxs.length ≤ rCap n T k₀ := by
  classical
  dsimp only
  have hinvT := multiscaleStages_invariants hn hk₀ X T
  rcases hinvT with ⟨hndT, hleT, hlenT, hlen_lens, hsum_lens, _, hprefT⟩
  let st := multiscaleStages n k₀ X T
  let len0 := st.2.2[0]'(by change 0 < (multiscaleStages n k₀ X T).2.2.length; omega)
  let anchorIdxs := (List.range st.1.length).filter (fun k => decide (k < len0) ∨ st.2.1[k]!)
  have hsub_count : anchorIdxs.length ≤
      (st.2.1.take len0).count false + st.2.1.count true := by
    have hsplit : ∀ (l : List Bool) (a : ℕ),
        ((List.range l.length).filter (fun k => decide (k < a) ∨ l[k]!)).length ≤
          (l.take a).count false + l.count true := by
      intro l a
      have hsub : ((List.range l.length).filter (fun k => decide (k < a) ∨ l[k]!)).length ≤
          ((List.range (min a l.length)).filter (fun k => l[k]! = false)).length +
          ((List.range l.length).filter (fun k => l[k]! = true)).length := by
        have hinc : (List.range l.length).filter (fun k => decide (k < a) ∨ l[k]!) ⊆
            ((List.range (min a l.length)).filter (fun k => l[k]! = false)) ++
            ((List.range l.length).filter (fun k => l[k]! = true)) := by
          intro k hk
          rw [List.mem_filter, List.mem_range] at hk
          rcases hk with ⟨hk_lt, hcond⟩
          rw [List.mem_append, List.mem_filter, List.mem_filter, List.mem_range, List.mem_range]
          cases hlk : l[k]! with
          | true => right; exact ⟨hk_lt, rfl⟩
          | false =>
            left
            simp only [hlk, Bool.false_eq_true, or_false, decide_eq_true_eq] at hcond
            exact ⟨lt_min hcond hk_lt, rfl⟩
        have hnd_lhs : ((List.range l.length).filter (fun k => decide (k < a) ∨ l[k]!)).Nodup :=
          List.Nodup.filter _ List.nodup_range
        have hcard_le : ((List.range l.length).filter (fun k =>
          decide (k < a) ∨ l[k]!)).toFinset.card ≤
            (((List.range (min a l.length)).filter (fun k => l[k]! = false)) ++
            ((List.range l.length).filter (fun k => l[k]! = true))).toFinset.card :=
          Finset.card_le_card (fun x hx => List.mem_toFinset.mpr (hinc (List.mem_toFinset.mp hx)))
        have hle_len := (List.toFinset_card_of_nodup hnd_lhs) ▸ hcard_le
        have hle_rhs : (((List.range (min a l.length)).filter (fun k => l[k]! = false)) ++
            ((List.range l.length).filter (fun k => l[k]! = true))).toFinset.card ≤
            (((List.range (min a l.length)).filter (fun k => l[k]! = false)) ++
            ((List.range l.length).filter (fun k => l[k]! = true))).length :=
          List.toFinset_card_le _
        have htot := le_trans hle_len hle_rhs
        simpa [List.length_append] using htot
      have hc_true : ((List.range l.length).filter (fun k => l[k]! = true)).length = l.count true :=
        by
        clear hsub
        induction l using List.reverseRecOn with
        | nil => simp
        | append_singleton xs x ih =>
          rw [List.length_append, List.length_singleton, List.range_succ, List.filter_append,
            List.length_append, List.count_append, List.count_singleton']
          have heq_filt : (List.range xs.length).filter (fun k => (xs ++ [x])[k]! = true) =
              (List.range xs.length).filter (fun k => xs[k]! = true) := by
            refine List.filter_congr (fun k hk => ?_)
            have hk' : k < xs.length := List.mem_range.mp hk
            simp [List.getElem!_eq_getElem?_getD, List.getElem?_append_left hk']
          rw [heq_filt, ih]
          cases x <;> simp [List.getElem!_eq_getElem?_getD]
      have hc_false : ((List.range (min a l.length)).filter (fun k => l[k]! = false)).length =
          (l.take a).count false := by
        clear hsub hc_true
        have hlen_tk : (l.take a).length = min a l.length := List.length_take
        rw [← hlen_tk]
        have heq_filt : (List.range (l.take a).length).filter (fun k => l[k]! = false) =
            (List.range (l.take a).length).filter (fun k => (l.take a)[k]! = false) := by
          refine List.filter_congr (fun k hk => ?_)
          have hk' : k < (l.take a).length := List.mem_range.mp hk
          have hka : k < a := by rw [hlen_tk] at hk'; exact (lt_min_iff.mp hk').1
          have hkl : k < l.length := by rw [hlen_tk] at hk'; exact (lt_min_iff.mp hk').2
          simp [List.getElem!_eq_getElem?_getD, List.getElem?_take_of_lt hka,
            List.getElem?_eq_getElem hkl]
        rw [heq_filt]
        clear hlen_tk heq_filt
        induction (l.take a) using List.reverseRecOn with
        | nil => simp
        | append_singleton xs x ih =>
          rw [List.length_append, List.length_singleton, List.range_succ, List.filter_append,
            List.length_append, List.count_append, List.count_singleton']
          have heq2 : (List.range xs.length).filter (fun k => (xs ++ [x])[k]! = false) =
              (List.range xs.length).filter (fun k => xs[k]! = false) := by
            refine List.filter_congr (fun k hk => ?_)
            have hk' : k < xs.length := List.mem_range.mp hk
            simp [List.getElem!_eq_getElem?_getD, List.getElem?_append_left hk']
          rw [heq2, ih]
          cases x <;> simp [List.getElem!_eq_getElem?_getD]
      omega
    have hlen_raw : anchorIdxs.length =
        ((List.range st.2.1.length).filter (fun k => decide (k < len0) ∨ st.2.1[k]!)).length := by
      dsimp only [anchorIdxs]
      rw [hlenT]
    rw [hlen_raw]
    exact hsplit st.2.1 len0
  -- Stage `0` has at most `⌊n log 2 / w_0⌋` determinant jumps.
  have htake0_B : st.2.1.take len0 = (multiscaleStages n k₀ X 0).2.1 := by
    have hp0 := (hprefT 0 (Nat.zero_le T)).2.1
    have hlt0 : 0 < st.2.2.length := by change 0 < (multiscaleStages n k₀ X T).2.2.length; omega
    have htk1 : st.2.2.take 1 = [st.2.2[0]'hlt0] := by
      rw [List.take_one, List.head?_eq_getElem?, List.getElem?_eq_getElem hlt0]
      rfl
    have hsum1 : (st.2.2.take 1).sum = len0 := by
      rw [htk1]
      simp [len0]
    rw [← hsum1]
    exact hp0
  have hfalse0_le : (st.2.1.take len0).count false ≤
      Nat.floor ((n : ℝ) * Real.log 2 / (Real.log (n : ℝ) / 20)) := by
    rw [htake0_B]
    have hw0 : 0 < wThresh n 0 := by
      have hlog : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
      linarith [wThresh_ge_log_div_twenty hn 0]
    have hsc0 := greedyStageAux_step_counts (dyadicR_gt_one 0) hk₀ hw0 X [] []
      List.nodup_nil rfl n
    dsimp only [multiscaleStages] at hsc0 ⊢
    rcases hsc0 with ⟨_, _, hpot0, _⟩
    simp only [List.length_nil, List.drop_zero, List.map_nil] at hpot0
    have hphi_le : minPotential (dyadicR 0)
      (anchorLattice
        ((greedyStageAux (dyadicR 0) (wThresh n 0) (dyadicR_gt_one 0) k₀ X [] [] n).1.map
        (fun i j => X i j)))
        (dyadicR_gt_one 0) (L_W_le_ZVec _) ≤ 0 := minPotential_le_zero _ _
    have hphi_ge : -(n : ℝ) * Real.log (dyadicR 0) ≤
        minPotential (dyadicR 0) (anchorLattice []) (dyadicR_gt_one 0) (L_W_le_ZVec _) :=
          minPotential_ge_neg_n_log _ _
    have hR0 : dyadicR 0 = 2 := by unfold dyadicR; norm_num
    have hlog_eq : Real.log (dyadicR 0) = Real.log 2 := congrArg Real.log hR0
    rw [hlog_eq] at hphi_ge
    have hw0_ge : Real.log (n : ℝ) / 20 ≤ wThresh n 0 := wThresh_ge_log_div_twenty hn 0
    have hlog_pos : 0 < Real.log (n : ℝ) / 20 := by
      have hlog : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
      linarith
    apply Nat.le_floor
    rw [le_div_iff₀ hlog_pos]
    have hmul : ((greedyStageAux (dyadicR 0) (wThresh n 0) (dyadicR_gt_one 0) k₀ X []
      [] n).2.count false : ℝ) *
        (Real.log (n : ℝ) / 20) ≤
        ((greedyStageAux (dyadicR 0) (wThresh n 0) (dyadicR_gt_one 0) k₀ X [] [] n).2.count
          false : ℝ) *
        wThresh n 0 :=
      mul_le_mul_of_nonneg_left hw0_ge (Nat.cast_nonneg _)
    linarith
  -- Each stage has at most `n / k₀` rank jumps; induction on the stage.
  have htrue_le : ∀ t : ℕ, (multiscaleStages n k₀ X t).2.1.count true ≤
    (t + 1) * (n / k₀) := by
    intro t
    induction t with
    | zero =>
      have hw0 : 0 < wThresh n 0 := by
        have hlog : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
        linarith [wThresh_ge_log_div_twenty hn 0]
      have hsc0 := greedyStageAux_step_counts (dyadicR_gt_one 0) hk₀ hw0 X [] []
        List.nodup_nil rfl n
      dsimp only [multiscaleStages] at hsc0 ⊢
      rcases hsc0 with ⟨_, hrk0, _, _⟩
      simp only [List.length_nil, List.drop_zero, List.map_nil] at hrk0
      have hrk_init : largestMinimizerRank (dyadicR 0)
          (anchorLattice ([] : List (Fin n → ℤ))) ≤ n :=
        largestMinimizerRank_le_n (dyadicR_gt_one 0) (L_W_le_ZVec _)
      rw [Nat.one_mul, Nat.le_div_iff_mul_le hk₀]
      omega
    | succ t ih_t =>
      have hinv_t := multiscaleStages_invariants hn hk₀ X t
      rcases hinv_t with ⟨hnd_t, _, hlen_t, _, _, _, _⟩
      have hwt1 : 0 < wThresh n (t + 1) := by
        have hlog : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
        linarith [wThresh_ge_log_div_twenty hn (t + 1)]
      let prev := multiscaleStages n k₀ X t
      have hpref1 := greedyStageAux_prefix_and_nodup (dyadicR_gt_one (t + 1)) hk₀ hwt1 X
        prev.1 prev.2.1 hnd_t hlen_t n
      rcases hpref1 with ⟨⟨extI, extB, _, hB, _⟩, _, _, _⟩
      have hsc1 := greedyStageAux_step_counts (dyadicR_gt_one (t + 1)) hk₀ hwt1 X
        prev.1 prev.2.1 hnd_t hlen_t n
      dsimp only [multiscaleStages] at hsc1 ⊢
      rcases hsc1 with ⟨_, hrk1, _, _⟩
      have hdropB : (greedyStageAux (dyadicR (t + 1)) (wThresh n (t + 1))
          (dyadicR_gt_one (t + 1)) k₀ X prev.1 prev.2.1 n).2.drop prev.2.1.length = extB := by
        rw [hB]
        simp
      rw [hdropB] at hrk1
      have hrk_init : largestMinimizerRank (dyadicR (t + 1))
          (anchorLattice (prev.1.map (fun i j => X i j))) ≤ n :=
        largestMinimizerRank_le_n (dyadicR_gt_one (t + 1)) (L_W_le_ZVec _)
      have hextB_true : extB.count true ≤ n / k₀ := by
        rw [Nat.le_div_iff_mul_le hk₀]
        omega
      have hcount_split : (greedyStageAux (dyadicR (t + 1)) (wThresh n (t + 1))
          (dyadicR_gt_one (t + 1)) k₀ X prev.1 prev.2.1 n).2.count true =
          prev.2.1.count true + extB.count true := by
        rw [hB, List.count_append]
      rw [hcount_split]
      have hprev_true : prev.2.1.count true = (multiscaleStages n k₀ X t).2.1.count true := rfl
      have hmul_succ : (t + 1 + 1) * (n / k₀) = (t + 1) * (n / k₀) + n / k₀ := by ring
      omega
  calc
    anchorIdxs.length ≤ (st.2.1.take len0).count false + st.2.1.count true := hsub_count
    _ ≤ Nat.floor ((n : ℝ) * Real.log 2 / (Real.log (n : ℝ) / 20)) + (T + 1) * (n / k₀) :=
      Nat.add_le_add hfalse0_le (htrue_le T)
    _ = rCap n T k₀ := by unfold rCap; ring

end MultiscaleStages

end HadamardCount.Multiscale
