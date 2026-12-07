/-
Copyright (c) 2026 Benedek Blackthorn. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benedek Blackthorn
-/
module

public import HadamardCount.GramMatrix.HadamardMatrix
public import HadamardCount.Counting.SingleScale.LargestMinimizer
public import HadamardCount.Counting.SingleScale.StableBallCount
public import HadamardCount.Counting.CodeCountArithmetic

/-!
# The single-scale code for square sign matrices

The proof of Theorem 3.3 for `n × n` sign matrices. The greedy rule of Step 1
selects the anchors (`greedyAnchors`); the code records their indices and the
signs of their rows (`signAnchorCode`); Step 2 bounds the sign realizations of `G`
with a given code (`realizations_ncard_le`). With the scalar bound of
`CodeCountArithmetic`, this gives `square_sign_realization_count_le_loglog_large`:
for large `n`, every `G` has at most `2^{C n² log log(n + 3) / log(n + 3)}` sign
realizations of size `n × n`.
-/

public section

namespace HadamardCount.SingleScale

open CodeCountArithmetic (anchorProjectionFactor anchorProjectionFactor_nonneg)
open Module Real Matrix
open ReverseMinkowski
open Submission.QuotientLattice
open scoped Real BigOperators

section CodeCount

/-- Codes that record at most `S` anchor indices, each with the signs of its row. -/
abbrev SignAnchorCode (n S : ℕ) :=
  Σ s : Fin (S + 1), (Fin s.val → Fin n) × (Fin s.val → (Fin n → Bool))

/-- The sign row of a Boolean vector, with `true ↦ 1` and `false ↦ -1`. -/
@[expose]
def boolToSignVec {n : ℕ} (b : Fin n → Bool) : Fin n → ℤ :=
  fun j => HadamardCount.PartialHadamard.extensionSign (b j)

/-- The Boolean vector that marks the entries equal to `1`. -/
@[expose]
def signVecToBool {n : ℕ} (r : Fin n → ℤ) : Fin n → Bool :=
  fun j => decide (r j = 1)

theorem boolToSignVec_signVecToBool {n : ℕ} {r : Fin n → ℤ}
    (hr : ∀ j : Fin n, r j = 1 ∨ r j = -1) :
    boolToSignVec (signVecToBool r) = r := by
  ext j
  rcases hr j with h1 | h1
  · simp [boolToSignVec, HadamardCount.PartialHadamard.extensionSign, signVecToBool, h1]
  · simp [boolToSignVec, HadamardCount.PartialHadamard.extensionSign, signVecToBool, h1]

/-- The anchor rows that a code records. -/
@[expose]
def anchorsOfCode {n S : ℕ} (τ : SignAnchorCode n S) : List (Fin n → ℤ) :=
  List.ofFn (fun k : Fin τ.1.val => boolToSignVec (τ.2.2 k))

/-- For `n ≥ 1` there are at most `(S + 1) (n 2ⁿ)^S` codes with at most `S` anchors. -/
theorem card_signAnchorCode {n S : ℕ} (hn : 1 ≤ n) :
    (Fintype.card (SignAnchorCode n S) : ℝ) ≤
      (S + 1 : ℝ) * ((n : ℝ) * (2 : ℝ) ^ n) ^ S := by
  have hcard : Fintype.card (SignAnchorCode n S) =
      ∑ s : Fin (S + 1), (n * 2 ^ n) ^ s.val := by
    rw [Fintype.card_sigma]
    refine Finset.sum_congr rfl (fun s _ => ?_)
    rw [Fintype.card_prod, Fintype.card_pi, Fintype.card_pi]
    simp [Finset.prod_const, Fintype.card_fin, mul_pow]
  rw [hcard]
  push_cast
  have hbase : (1 : ℝ) ≤ (n : ℝ) * (2 : ℝ) ^ n := by
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num)
    nlinarith
  calc
    (∑ s : Fin (S + 1), ((n : ℝ) * (2 : ℝ) ^ n) ^ s.val)
        ≤ ∑ _s : Fin (S + 1), ((n : ℝ) * (2 : ℝ) ^ n) ^ S := by
          refine Finset.sum_le_sum (fun s _ => ?_)
          exact pow_le_pow_right₀ hbase (Nat.le_of_lt_succ s.isLt)
    _ = (S + 1 : ℝ) * ((n : ℝ) * (2 : ℝ) ^ n) ^ S := by
          simp [Finset.sum_const, Fintype.card_fin]

/-- One step of the greedy rule of Step 1 of the proof of Theorem 3.3: the least row index
whose row lowers the rank of the largest minimizer by at least `b₀` or raises its
potential by more than `w`, if there is one. -/
@[expose]
noncomputable def anchorStep {n : ℕ} {R : ℝ} (hR : 1 < R) (w : ℝ) (b₀ : ℕ)
    (X : Matrix (Fin n) (Fin n) ℤ) (idxs : List (Fin n)) : Option (Fin n) := by
  classical
  let anchors := idxs.map (fun i j => X i j)
  let L := anchorLattice anchors
  let U := largestMinimizer R L
  let _ : DiscreteTopology U := largestMinimizer_discrete hR (L_W_le_ZVec _)
  let good : Finset (Fin n) := Finset.univ.filter (fun i =>
    let L' := stepLattice L (fun j => X i j)
    let U' := largestMinimizer R L'
    let _ : DiscreteTopology U' :=
      largestMinimizer_discrete hR (le_trans (L_step_le L _) (L_W_le_ZVec _))
    b₀ ≤ Module.finrank ℤ U - Module.finrank ℤ U' ∨
      w < potential R U' - potential R U)
  exact if h : good.Nonempty then some (good.min' h) else none

/-- The anchor indices after `k` steps of the greedy rule; a step that finds no index
leaves the list unchanged. -/
@[expose]
noncomputable def greedyAnchorsAux {n : ℕ} {R : ℝ} (hR : 1 < R) (w : ℝ) (b₀ : ℕ)
    (X : Matrix (Fin n) (Fin n) ℤ) : ℕ → List (Fin n)
  | 0 => []
  | k + 1 =>
    let idxs := greedyAnchorsAux hR w b₀ X k
    match anchorStep hR w b₀ X idxs with
    | none => idxs
    | some i => idxs ++ [i]

/-- The anchor indices after `n` steps of the greedy rule. -/
@[expose]
noncomputable def greedyAnchors {n : ℕ} {R : ℝ} (hR : 1 < R) (w : ℝ) (b₀ : ℕ)
    (X : Matrix (Fin n) (Fin n) ℤ) : List (Fin n) :=
  greedyAnchorsAux hR w b₀ X n

private theorem anchorSubspace_append {n : ℕ} (l : List (Fin n → ℤ)) (r : Fin n → ℤ) :
    anchorSubspace (l ++ [r]) = anchorSubspace l ⊔ Submodule.span ℝ {rowVec r} := by
  apply le_antisymm
  · rw [anchorSubspace, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    by_cases hi : i.val < l.length
    · refine Submodule.mem_sup_left (Submodule.subset_span ⟨⟨i.val, hi⟩, ?_⟩)
      simp [List.getElem_append_left hi]
    · have heq : i.val = l.length := by
        have hlt := i.isLt
        simp only [List.length_append, List.length_singleton] at hlt
        omega
      refine Submodule.mem_sup_right ?_
      have hget : (l ++ [r])[i.val] = r := by
        rw [List.getElem_append_right (by omega)]
        simp [heq]
      dsimp only
      rw [Fin.getElem_fin, hget]
      exact Submodule.subset_span (Set.mem_singleton _)
  · refine sup_le ?_ ?_
    · rw [anchorSubspace, Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      refine Submodule.subset_span ⟨⟨i.val, by simp⟩, ?_⟩
      simp [List.getElem_append_left i.isLt]
    · rw [Submodule.span_singleton_le_iff_mem]
      refine Submodule.subset_span ⟨⟨l.length, by simp⟩, ?_⟩
      simp

/-- Appending the anchor row `r` cuts the saturated lattice down to its vectors
orthogonal to `r`. -/
theorem L_W_append {n : ℕ} (l : List (Fin n → ℤ)) (r : Fin n → ℤ) :
    anchorLattice (l ++ [r]) = stepLattice (anchorLattice l) r := by
  have hsub : (anchorSubspace (l ++ [r]))ᗮ =
      (anchorSubspace l)ᗮ ⊓ (Submodule.span ℝ {rowVec r})ᗮ := by
    rw [anchorSubspace_append]
    ext v
    simp only [Submodule.mem_inf, Submodule.mem_orthogonal, Submodule.mem_sup]
    constructor
    · intro hv
      refine ⟨fun u hu => hv u ⟨u, hu, 0, Submodule.zero_mem _, add_zero u⟩,
        fun w hw => hv w ⟨0, Submodule.zero_mem _, w, hw, zero_add w⟩⟩
    · rintro ⟨hl, hr⟩ _ ⟨u, hu, w, hw, rfl⟩
      rw [inner_add_left, hl u hu, hr w hw, add_zero]
  ext x
  simp only [anchorLattice, stepLattice, anchorOrth, Submodule.mem_inf]
  constructor
  · rintro ⟨hxO, hxZ⟩
    have hxO' : x ∈ (anchorSubspace l)ᗮ ⊓ (Submodule.span ℝ {rowVec r})ᗮ := by
      rw [← hsub]
      exact hxO
    exact ⟨⟨hxO'.1, hxZ⟩, hxO'.2⟩
  · rintro ⟨⟨hxO₁, hxZ⟩, hxO₂⟩
    refine ⟨?_, hxZ⟩
    change x ∈ (anchorSubspace (l ++ [r]))ᗮ
    rw [hsub]
    exact ⟨hxO₁, hxO₂⟩

private theorem not_mem_of_anchorStep_some {n : ℕ} {R w : ℝ} {b₀ : ℕ}
    (hR : 1 < R) (hb₀ : 1 ≤ b₀) (hw : 0 < w)
    (X : Matrix (Fin n) (Fin n) ℤ) (idxs : List (Fin n)) {i : Fin n}
    (hstep : anchorStep hR w b₀ X idxs = some i) :
    i ∉ idxs := by
  classical
  unfold anchorStep at hstep
  dsimp only at hstep
  split_ifs at hstep with hne
  · simp only [Option.some.injEq] at hstep
    have hmem_good := Finset.min'_mem _ hne
    rw [hstep, Finset.mem_filter] at hmem_good
    intro hi_in
    rcases List.mem_iff_getElem.1 hi_in with ⟨k, hk, hget⟩
    have hrow : rowVec (fun j => X i j) ∈ anchorSubspace (idxs.map (fun i j => X i j)) := by
      refine Submodule.subset_span ⟨⟨k, by simp [hk]⟩, ?_⟩
      simp [hget]
    have hL_eq : stepLattice (anchorLattice (idxs.map (fun i j => X i j))) (fun j => X i j) =
        anchorLattice (idxs.map (fun i j => X i j)) :=
      L_step_eq_self_of_mem _ _ hrow
    rcases hmem_good.2 with hrank | hpot
    · have hfin : Module.finrank ℤ (largestMinimizer R
        (stepLattice (anchorLattice (idxs.map (fun i j => X i j))) (fun j => X i j))) =
          Module.finrank ℤ (largestMinimizer R (anchorLattice (idxs.map (fun i j => X i j)))) := by
        rw [hL_eq]
      rw [hfin, Nat.sub_self] at hrank
      omega
    · have : DiscreteTopology (largestMinimizer R (anchorLattice (idxs.map (fun i j => X i j)))) :=
        largestMinimizer_discrete hR (L_W_le_ZVec _)
      have : DiscreteTopology (largestMinimizer R
        (stepLattice (anchorLattice (idxs.map (fun i j => X i j))) (fun j => X i j))) :=
        largestMinimizer_discrete hR (le_trans (L_step_le _ _) (L_W_le_ZVec _))
      have hp : potential R (largestMinimizer R
        (stepLattice (anchorLattice (idxs.map (fun i j => X i j))) (fun j => X i j))) -
          potential R (largestMinimizer R (anchorLattice (idxs.map (fun i j => X i j)))) = 0 := by
        have hpe := potential_eq_of_eq (R := R) (congrArg (largestMinimizer R) hL_eq)
        linarith
      linarith

private theorem greedyAnchorsAux_nodup_or_stopped {n : ℕ} {R w : ℝ} {b₀ : ℕ}
    (hR : 1 < R) (hb₀ : 1 ≤ b₀) (hw : 0 < w) (X : Matrix (Fin n) (Fin n) ℤ) :
    ∀ k : ℕ,
      anchorStep hR w b₀ X (greedyAnchorsAux hR w b₀ X k) = none ∨
        ((greedyAnchorsAux hR w b₀ X k).length = k ∧
          (greedyAnchorsAux hR w b₀ X k).Nodup)
  | 0 => Or.inr ⟨rfl, List.nodup_nil⟩
  | k + 1 => by
    dsimp only [greedyAnchorsAux]
    cases hstep : anchorStep hR w b₀ X (greedyAnchorsAux hR w b₀ X k) with
    | none =>
      exact Or.inl hstep
    | some i =>
      rcases greedyAnchorsAux_nodup_or_stopped hR hb₀ hw X k with hnone | ⟨hlen, hnd⟩
      · rw [hstep] at hnone
        cases hnone
      · right
        have hi : i ∉ greedyAnchorsAux hR w b₀ X k :=
          not_mem_of_anchorStep_some hR hb₀ hw X _ hstep
        refine ⟨?_, ?_⟩
        · simp [hlen]
        · exact List.nodup_append.mpr ⟨hnd, List.nodup_singleton i,
            fun a ha b hb hEq => hi (List.mem_singleton.mp hb ▸ hEq ▸ ha)⟩

/-- After `n` steps of the greedy rule, every row has rank drop less than `b₀` and
potential rise at most `w`. -/
theorem greedyAnchors_stopped {n : ℕ} {R w : ℝ} {b₀ : ℕ}
    (hR : 1 < R) (hb₀ : 1 ≤ b₀) (hw : 0 < w) (X : Matrix (Fin n) (Fin n) ℤ) :
    ∀ i : Fin n,
      let anchors := (greedyAnchors hR w b₀ X).map (fun i j => X i j)
      let L := anchorLattice anchors
      let U := largestMinimizer R L
      let L' := stepLattice L (fun j => X i j)
      let U' := largestMinimizer R L'
      have : DiscreteTopology U := largestMinimizer_discrete hR (L_W_le_ZVec _)
      have : DiscreteTopology U' :=
        largestMinimizer_discrete hR (le_trans (L_step_le L _) (L_W_le_ZVec _))
      Module.finrank ℤ U - Module.finrank ℤ U' < b₀ ∧
      potential R U' - potential R U ≤ w := by
  classical
  have hnone : anchorStep hR w b₀ X (greedyAnchors hR w b₀ X) = none := by
    rcases greedyAnchorsAux_nodup_or_stopped hR hb₀ hw X n with hstop | ⟨hlen, hnd⟩
    · exact hstop
    · by_contra hne
      cases hstep : anchorStep hR w b₀ X (greedyAnchors hR w b₀ X) with
      | none => exact hne hstep
      | some i =>
        have hi_notin : i ∉ greedyAnchors hR w b₀ X :=
          not_mem_of_anchorStep_some hR hb₀ hw X _ hstep
        have hcard : (greedyAnchors hR w b₀ X).toFinset.card = n := by
          change (greedyAnchorsAux hR w b₀ X n).toFinset.card = n
          rw [List.toFinset_card_of_nodup hnd, hlen]
        have huniv : (greedyAnchors hR w b₀ X).toFinset = Finset.univ :=
          Finset.eq_univ_of_card _ (by simpa [Fintype.card_fin] using hcard)
        have hi_in : i ∈ greedyAnchors hR w b₀ X := by
          rw [← List.mem_toFinset, huniv]
          exact Finset.mem_univ i
        exact hi_notin hi_in
  intro i
  dsimp only
  let anchors := (greedyAnchors hR w b₀ X).map (fun i j => X i j)
  let L := anchorLattice anchors
  let U := largestMinimizer R L
  let L' := stepLattice L (fun j => X i j)
  let U' := largestMinimizer R L'
  have : DiscreteTopology U := largestMinimizer_discrete hR (L_W_le_ZVec _)
  have : DiscreteTopology U' :=
    largestMinimizer_discrete hR (le_trans (L_step_le L _) (L_W_le_ZVec _))
  unfold anchorStep at hnone
  dsimp only at hnone
  split_ifs at hnone with hgood
  rw [Finset.not_nonempty_iff_eq_empty] at hgood
  have hi_not : i ∉ Finset.univ.filter (fun i =>
      let L := anchorLattice anchors
      let U := largestMinimizer R L
      let L' := stepLattice L (fun j => X i j)
      let U' := largestMinimizer R L'
      let _ : DiscreteTopology U := largestMinimizer_discrete hR (L_W_le_ZVec _)
      let _ : DiscreteTopology U' :=
        largestMinimizer_discrete hR (le_trans (L_step_le L _) (L_W_le_ZVec _))
      b₀ ≤ Module.finrank ℤ U - Module.finrank ℤ U' ∨
        w < potential R U' - potential R U) := by
    rw [hgood]
    exact Finset.notMem_empty i
  rw [Finset.mem_filter, not_and_or] at hi_not
  have hnot_cond : ¬ (b₀ ≤ Module.finrank ℤ U - Module.finrank ℤ U' ∨
      w < potential R U' - potential R U) := by
    rcases hi_not with h | h
    · exact False.elim (h (Finset.mem_univ i))
    · convert h using 4
  rw [not_or, not_le, not_lt] at hnot_cond
  exact hnot_cond

private theorem greedyAnchorsAux_potential_rank_invariant {n : ℕ} {R w : ℝ} {b₀ : ℕ}
    (hR : 1 < R) (hw : 0 < w) (X : Matrix (Fin n) (Fin n) ℤ) :
    ∀ k : ℕ,
      let idxs := greedyAnchorsAux hR w b₀ X k
      let L := anchorLattice (idxs.map (fun i j => X i j))
      let U := largestMinimizer R L
      let U₀ := largestMinimizer R (anchorLattice ([] : List (Fin n → ℤ)))
      have : DiscreteTopology U := largestMinimizer_discrete hR (L_W_le_ZVec _)
      have : DiscreteTopology U₀ := largestMinimizer_discrete hR (L_W_le_ZVec _)
      ∃ rSteps pSteps : ℕ,
        idxs.length ≤ rSteps + pSteps ∧
        rSteps * b₀ + Module.finrank ℤ U ≤ Module.finrank ℤ U₀ ∧
        (pSteps : ℝ) * w ≤ potential R U - potential R U₀
  | 0 => by
    refine ⟨0, 0, ?_, ?_, ?_⟩
    · simp [greedyAnchorsAux]
    · simp only [greedyAnchorsAux, zero_mul, zero_add]
      exact le_rfl
    · simp [greedyAnchorsAux]
  | k + 1 => by
    dsimp only [greedyAnchorsAux]
    rcases greedyAnchorsAux_potential_rank_invariant hR hw X k with ⟨rS, pS, hlen, hrk, hpot⟩
    let idxs := greedyAnchorsAux hR w b₀ X k
    let L := anchorLattice (idxs.map (fun i j => X i j))
    let U := largestMinimizer R L
    let U₀ := largestMinimizer R (anchorLattice ([] : List (Fin n → ℤ)))
    have : DiscreteTopology U := largestMinimizer_discrete hR (L_W_le_ZVec _)
    have : DiscreteTopology U₀ := largestMinimizer_discrete hR (L_W_le_ZVec _)
    cases hstep : anchorStep hR w b₀ X idxs with
    | none =>
      exact ⟨rS, pS, hlen, hrk, hpot⟩
    | some i =>
      let L' := stepLattice L (fun j => X i j)
      let U' := largestMinimizer R L'
      have hL_le : L ≤ ZVec n := L_W_le_ZVec _
      have hL'_le : L' ≤ L := L_step_le L _
      have hpL' : Primitive L' L := primitive_L_step L _
      have : DiscreteTopology U' := largestMinimizer_discrete hR (le_trans hL'_le hL_le)
      have hi_good : b₀ ≤ Module.finrank ℤ U - Module.finrank ℤ U' ∨
          w < potential R U' - potential R U := by
        have hstep' := hstep
        unfold anchorStep at hstep'
        dsimp only at hstep'
        split_ifs at hstep' with hne
        simp only [Option.some.injEq] at hstep'
        have hm := Finset.min'_mem _ hne
        rw [hstep', Finset.mem_filter] at hm
        convert hm.2 using 3
      have hL_next : anchorLattice ((idxs ++ [i]).map (fun i j => X i j)) = L' := by
        rw [List.map_append, List.map_singleton, L_W_append]
      rcases largestMinimizer_le_of_primitive hR hL_le hL'_le hpL' with ⟨hU'_U, hpot_mono⟩
      have : Module.Free ℤ U := instModuleFree_of_discrete_submodule U
      have : Module.Finite ℤ U := instModuleFinite_of_discrete_submodule U
      have : Module.Free ℤ U' := instModuleFree_of_discrete_submodule U'
      have : Module.Finite ℤ U' := instModuleFinite_of_discrete_submodule U'
      have hrk_mono : Module.finrank ℤ U' ≤ Module.finrank ℤ U :=
        Submission.QuotientLattice.finrank_le_of_le hU'_U
      rcases hi_good with hr_step | hp_step
      · refine ⟨rS + 1, pS, ?_, ?_, ?_⟩
        · simp only [List.length_append, List.length_singleton]
          omega
        · have hsub : (rS + 1) * b₀ + Module.finrank ℤ U' ≤
            rS * b₀ + Module.finrank ℤ U := by
            have hsum : (rS + 1) * b₀ = rS * b₀ + b₀ := by ring
            omega
          have hgoal : (rS + 1) * b₀ + Module.finrank ℤ U' ≤ Module.finrank ℤ U₀ :=
            le_trans hsub hrk
          change (rS + 1) * b₀ +
              Module.finrank ℤ (largestMinimizer R
                (anchorLattice ((idxs ++ [i]).map (fun i j => X i j)))) ≤
            Module.finrank ℤ U₀
          rw [hL_next]
          exact hgoal
        · have hgoal : (pS : ℝ) * w ≤ potential R U' - potential R U₀ := by linarith
          let _ : DiscreteTopology (largestMinimizer R
              (anchorLattice ((idxs ++ [i]).map (fun i j => X i j)))) :=
            largestMinimizer_discrete hR (L_W_le_ZVec _)
          have hpot_eq := potential_eq_of_eq (R := R) (congrArg (largestMinimizer R) hL_next)
          linarith
      · refine ⟨rS, pS + 1, ?_, ?_, ?_⟩
        · simp only [List.length_append, List.length_singleton]
          omega
        · have hgoal : rS * b₀ + Module.finrank ℤ U' ≤ Module.finrank ℤ U₀ := by
            have hsub : rS * b₀ + Module.finrank ℤ U' ≤ rS * b₀ + Module.finrank ℤ U :=
              Nat.add_le_add_left hrk_mono _
            exact le_trans hsub hrk
          change rS * b₀ +
              Module.finrank ℤ (largestMinimizer R
                (anchorLattice ((idxs ++ [i]).map (fun i j => X i j)))) ≤
            Module.finrank ℤ U₀
          rw [hL_next]
          exact hgoal
        · have hgoal : ((pS + 1 : ℕ) : ℝ) * w ≤ potential R U' - potential R U₀ := by
            push_cast
            linarith
          let _ : DiscreteTopology (largestMinimizer R
              (anchorLattice ((idxs ++ [i]).map (fun i j => X i j)))) :=
            largestMinimizer_discrete hR (L_W_le_ZVec _)
          have hpot_eq := potential_eq_of_eq (R := R) (congrArg (largestMinimizer R) hL_next)
          linarith

/-- The greedy rule selects at most `n / b₀ + ⌊n log R / w⌋` anchors. -/
theorem greedyAnchors_length_le {n : ℕ} {R w : ℝ} {b₀ : ℕ}
    (hR : 1 < R) (hw : 0 < w) (hb₀ : 1 ≤ b₀) (X : Matrix (Fin n) (Fin n) ℤ) :
    (greedyAnchors hR w b₀ X).length ≤ n / b₀ + Nat.floor ((n : ℝ) * Real.log R / w) := by
  unfold greedyAnchors
  rcases greedyAnchorsAux_potential_rank_invariant (b₀ := b₀) hR hw X n with ⟨rS, pS, hlen,
    hrk, hpot⟩
  let idxs := greedyAnchorsAux hR w b₀ X n
  let U := largestMinimizer R (anchorLattice (idxs.map (fun i j => X i j)))
  let U₀ := largestMinimizer R (anchorLattice ([] : List (Fin n → ℤ)))
  have : DiscreteTopology U := largestMinimizer_discrete hR (L_W_le_ZVec _)
  have : DiscreteTopology U₀ := largestMinimizer_discrete hR (L_W_le_ZVec _)
  have hrk_U₀ : Module.finrank ℤ U₀ ≤ n :=
    finrank_le_of_le_ZVec U₀ (le_trans (largestMinimizer_le hR (L_W_le_ZVec _)) (L_W_le_ZVec _))
  have hrS_le : rS ≤ n / b₀ := by
    rw [Nat.le_div_iff_mul_le hb₀]
    have hmul : rS * b₀ ≤ Module.finrank ℤ U₀ := le_trans (Nat.le_add_right _ _) hrk
    exact le_trans hmul hrk_U₀
  have hpot_U_le_zero : potential R U ≤ 0 := by
    have hbot : (⊥ : Submodule ℤ (EuclideanSpace ℝ (Fin n))) ≤ anchorLattice (idxs.map (fun i j =>
      X i j)) := bot_le
    have hpbot : Primitive (⊥ : Submodule ℤ (EuclideanSpace ℝ (Fin n)))
      (anchorLattice (idxs.map (fun i j => X i j))) := by
      intro x
      simp [realSpan]
      intro h0
      rw [h0]
      exact Submodule.zero_mem _
    have : DiscreteTopology (⊥ : Submodule ℤ (EuclideanSpace ℝ (Fin n))) :=
      Commons.Lattice.Discrete.discreteTopology_of_le (n := n) (ℒ := ZVec n) (ℒ' := ⊥) bot_le
    have hmin := largestMinimizer_min hR (L_W_le_ZVec _) hbot hpbot
    have hbot_pot : potential R (⊥ : Submodule ℤ (EuclideanSpace ℝ (Fin n))) = 0 := by
      convert @potential_bot n R
    linarith
  have hpot_U₀_ge : -(n : ℝ) * Real.log R ≤ potential R U₀ :=
    potential_ge_neg_n_log hR U₀ (le_trans (largestMinimizer_le hR (L_W_le_ZVec _)) (L_W_le_ZVec _))
  have hpS_le : pS ≤ Nat.floor ((n : ℝ) * Real.log R / w) := by
    apply Nat.le_floor
    rw [le_div_iff₀ hw]
    linarith
  exact le_trans hlen (Nat.add_le_add hrS_le hpS_le)

/-- The code of `X`: the anchor indices and, for each anchor row, which entries equal
one. For a sign matrix these bits determine the anchor rows. -/
@[expose]
noncomputable def signAnchorCode {n : ℕ} (R w : ℝ) (b₀ : ℕ)
    (hR : 1 < R) (hw : 0 < w) (hb₀ : 1 ≤ b₀) (X : Matrix (Fin n) (Fin n) ℤ) :
    SignAnchorCode n (n / b₀ + Nat.floor ((n : ℝ) * Real.log R / w)) :=
  let idxs := greedyAnchors hR w b₀ X
  let hlen : idxs.length < (n / b₀ + Nat.floor ((n : ℝ) * Real.log R / w)) + 1 :=
    Nat.lt_succ_of_le (greedyAnchors_length_le hR hw hb₀ X)
  ⟨⟨idxs.length, hlen⟩,
    (fun k => idxs.get ⟨k.1, k.2⟩,
     fun k => signVecToBool (fun j => X (idxs.get ⟨k.1, k.2⟩) j))⟩

theorem anchorsOfCode_signAnchorCode {n : ℕ} {R w : ℝ} {b₀ : ℕ}
    (hR : 1 < R) (hw : 0 < w) (hb₀ : 1 ≤ b₀)
    {X : Matrix (Fin n) (Fin n) ℤ} (hsign : HadamardCount.IsSignMatrix n n X) :
    anchorsOfCode (signAnchorCode R w b₀ hR hw hb₀ X) =
      (greedyAnchors hR w b₀ X).map (fun i j => X i j) := by
  unfold anchorsOfCode signAnchorCode
  dsimp only
  apply List.ext_getElem
  · simp
  · intro m h1 h2
    simp only [List.getElem_ofFn, List.getElem_map]
    rw [boolToSignVec_signVecToBool (fun j => hsign _ j)]
    rfl

private theorem row_at_signAnchorCode_eq {n : ℕ} {R w : ℝ} {b₀ : ℕ}
    (hR : 1 < R) (hw : 0 < w) (hb₀ : 1 ≤ b₀)
    {X : Matrix (Fin n) (Fin n) ℤ} (hsign : HadamardCount.IsSignMatrix n n X)
    {τ : SignAnchorCode n (n / b₀ + Nat.floor ((n : ℝ) * Real.log R / w))}
    (hτ : signAnchorCode R w b₀ hR hw hb₀ X = τ) (k : Fin τ.1.val) :
    boolToSignVec (τ.2.2 k) = (fun j => X (τ.2.1 k) j) := by
  subst hτ
  exact boolToSignVec_signVecToBool (fun j => hsign _ j)

/-- An orthogonal projection does not increase the squared norm. -/
theorem proj_norm_sq_le {n : ℕ}
    (S : Submodule ℝ (EuclideanSpace ℝ (Fin n))) [S.HasOrthogonalProjection]
    (v : EuclideanSpace ℝ (Fin n)) :
    ‖S.starProjection v‖ ^ 2 ≤ ‖v‖ ^ 2 := by
  have hdecomp := proj_decomp S v
  have horth : inner ℝ (S.starProjection v) (Sᗮ.starProjection v) = 0 :=
    (Submodule.mem_orthogonal S _).1 (Submodule.starProjection_apply_mem Sᗮ v) _
      (Submodule.starProjection_apply_mem S v)
  have hpyth : ‖v‖ ^ 2 = ‖S.starProjection v‖ ^ 2 + ‖Sᗮ.starProjection v‖ ^ 2 := by
    calc
      ‖v‖ ^ 2 = inner ℝ v v := (real_inner_self_eq_norm_sq v).symm
      _ = inner ℝ (S.starProjection v + Sᗮ.starProjection v)
            (S.starProjection v + Sᗮ.starProjection v) := by
          conv_lhs => rw [hdecomp]
      _ = ‖S.starProjection v‖ ^ 2 + 2 * inner ℝ (S.starProjection v)
        (Sᗮ.starProjection v) +
            ‖Sᗮ.starProjection v‖ ^ 2 := by
          rw [inner_add_left, inner_add_right, inner_add_right,
            real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
            real_inner_comm (Sᗮ.starProjection v) (S.starProjection v)]
          ring
      _ = ‖S.starProjection v‖ ^ 2 + ‖Sᗮ.starProjection v‖ ^ 2 := by
          rw [horth]
          ring
  nlinarith [sq_nonneg ‖Sᗮ.starProjection v‖]

private theorem row_sub_mem_anchorLattice {n : ℕ} {X X₀ G : Matrix (Fin n) (Fin n) ℤ}
    (hG : X * Xᵀ = G) (hG₀ : X₀ * X₀ᵀ = G) (anchors : List (Fin n → ℤ))
    (hanchors : ∀ row ∈ anchors, ∃ a, (fun j => X a j) = row ∧
      (fun j => X₀ a j) = row) (i : Fin n) :
    rowVec (fun j => X i j) - rowVec (fun j => X₀ i j) ∈ anchorLattice anchors := by
  refine ⟨?_, Submodule.sub_mem (ZVec n) (rowVec_mem_ZVec _) (rowVec_mem_ZVec _)⟩
  change rowVec (fun j => X i j) - rowVec (fun j => X₀ i j) ∈ anchorOrth anchors
  rw [anchorOrth, anchorSubspace, Submodule.mem_orthogonal]
  intro v hv
  rw [Submodule.mem_span_range_iff_exists_fun] at hv
  rcases hv with ⟨c, rfl⟩
  rw [sum_inner]
  refine Finset.sum_eq_zero (fun j _ => ?_)
  rw [real_inner_smul_left]
  obtain ⟨a, ha, ha₀⟩ := hanchors _ (List.getElem_mem j.isLt)
  rw [Fin.getElem_fin, ← ha₀, inner_sub_right]
  have hleft : inner ℝ (rowVec (fun j => X₀ a j)) (rowVec (fun j => X i j)) =
    ((G a i : ℤ) : ℝ) := by
    rw [ha₀.trans ha.symm, rowVec_inner, ← hG]
    simp [Matrix.mul_apply, Matrix.transpose_apply]
  have hright : inner ℝ (rowVec (fun j => X₀ a j)) (rowVec (fun j => X₀ i j)) =
    ((G a i : ℤ) : ℝ) := by
    rw [rowVec_inner, ← hG₀]
    simp [Matrix.mul_apply, Matrix.transpose_apply]
  rw [hleft, hright, sub_self, mul_zero]

/-- Equal Grams and equal anchor rows place the two projected rows in the same translate. -/
theorem gram_projection_sub_mem {n : ℕ} {X X₀ G : Matrix (Fin n) (Fin n) ℤ}
    (hG : X * Xᵀ = G) (hG₀ : X₀ * X₀ᵀ = G) (anchors : List (Fin n → ℤ))
    (hanchors : ∀ row ∈ anchors, ∃ a, (fun j => X a j) = row ∧ (fun j => X₀ a j) = row)
    (S : Submodule ℝ (EuclideanSpace ℝ (Fin n))) (i : Fin n) :
    Sᗮ.starProjection (rowVec (fun j => X i j)) - Sᗮ.starProjection (rowVec (fun j => X₀ i j)) ∈
      quotLattice (anchorLattice anchors) S := by
  rw [← map_sub]
  exact Submodule.mem_map.mpr ⟨_, row_sub_mem_anchorLattice hG hG₀ anchors hanchors i, rfl⟩

/-- Assume the row satisfies both stopping bounds and has norm at most `radius`.
Its orthogonal projection onto the span of `largestMinimizer R L` lies in the
short-vector catalogue after multiplication by `R`. -/
theorem scaledProjection_mem_catalogue {n k₀ : ℕ} {R w radius : ℝ}
    {L : Submodule ℤ (EuclideanSpace ℝ (Fin n))} (hR : 1 < R) (hL : L ≤ ZVec n)
    (x : Fin n → ℤ) (hnorm : ‖rowVec x‖ ≤ radius)
    (hrank : Module.finrank ℤ (largestMinimizer R L) -
      Module.finrank ℤ (largestMinimizer R (stepLattice L x)) < k₀)
    (hpotential :
      let _ : DiscreteTopology (largestMinimizer R L) := largestMinimizer_discrete hR hL
      let _ : DiscreteTopology (largestMinimizer R (stepLattice L x)) :=
        largestMinimizer_discrete hR ((L_step_le L x).trans hL)
      potential R (largestMinimizer R (stepLattice L x)) - potential R (largestMinimizer R L) ≤ w) :
    let A := dualScaled R L hR hL
    let _ : DiscreteTopology A := dualScaled_discrete hR hL
    R • (realSpan (largestMinimizer R L)).starProjection (rowVec x) ∈
      shortSublatticeVectors A k₀ w (R * radius) := by
  dsimp only
  let U := largestMinimizer R L
  let A := dualScaled R L hR hL
  let _ : DiscreteTopology A := dualScaled_discrete hR hL
  let L₁ := stepLattice L x
  have hL₁ : L₁ ≤ L := L_step_le L x
  obtain ⟨hrank', hdet, hmem⟩ := dual_drop_det hR hL hL₁ (primitive_L_step L x)
  let M := A ⊓ (realSpan (largestMinimizer R L₁))ᗮ.restrictScalars ℤ
  have hM : M ≤ A := inf_le_left
  have hx : R • (realSpan U).starProjection (rowVec x) ∈ M := hmem x rfl
  have hnonneg : 0 ≤ R := (zero_lt_one.trans hR).le
  have hsize : ‖R • (realSpan U).starProjection (rowVec x)‖ ≤ R * radius := by
    rw [norm_smul, Real.norm_of_nonneg hnonneg]
    exact mul_le_mul_of_nonneg_left
      (((realSpan U).norm_starProjection_apply_le _).trans hnorm) hnonneg
  let _ : DiscreteTopology U := largestMinimizer_discrete hR hL
  let _ : DiscreteTopology (largestMinimizer R L₁) := largestMinimizer_discrete hR (hL₁.trans hL)
  refine ⟨hM hx, hsize, M, hM, hx, hrank' ▸ hrank, ?_⟩
  calc
    _ = Real.exp (potential R (largestMinimizer R L₁) - potential R U) := by
      convert hdet using 2
    _ ≤ Real.exp w := Real.exp_le_exp.mpr hpotential

/-- Step 2 of the proof of Theorem 3.3. A set of realizations of `G` that share their
anchor indices and anchor rows, with total squared norm at most `n²` and every row of
norm at most `rowRadius`, has at most
`(3/2)^n exp(π σ² n² / R²) (b₀ C_ball^{b₀} (4 N_row + 2)^{b₀})^n` elements. -/
theorem fixed_gram_realizations_ncard_le {n a : ℕ} {R w rowRadius : ℝ} {b₀ : ℕ}
    (hR : 1 < R) (hw : 0 < w) (hb₀ : 1 ≤ b₀)
    (G : Matrix (Fin n) (Fin n) ℤ) (realizationSet : Set (Matrix (Fin n) (Fin n) ℤ))
    (indices : Fin a → Fin n) (rows : Fin a → Fin n → ℤ)
    (hgram : ∀ X ∈ realizationSet, X * Xᵀ = G)
    (hrows : ∀ X ∈ realizationSet, ∀ k, rows k = (fun j => X (indices k) j))
    (hgreedy : ∀ X ∈ realizationSet,
      List.ofFn rows = (greedyAnchors hR w b₀ X).map (fun i j => X i j))
    (hnormSq : ∀ X ∈ realizationSet, ∑ i, ‖rowVec (fun j => X i j)‖ ^ 2 ≤ (n : ℝ) ^ 2)
    (hrow : ∀ X ∈ realizationSet, ∀ i, ‖rowVec (fun j => X i j)‖ ≤ rowRadius) :
    (realizationSet.ncard : ℝ) ≤ anchorProjectionFactor n b₀ R w rowRadius := by
  classical
  have hR_pos : 0 < R := lt_trans zero_lt_one hR
  by_cases hne : realizationSet.Nonempty
  · let X₀ : Matrix (Fin n) (Fin n) ℤ := Classical.choose hne
    have hX₀ : X₀ ∈ realizationSet := Classical.choose_spec hne
    let anchors := List.ofFn rows
    let L := anchorLattice anchors
    let U := largestMinimizer R L
    let Λ := quotLattice L (realSpan U)
    let A := dualScaled R L hR (L_W_le_ZVec anchors)
    have hL_le : L ≤ ZVec n := L_W_le_ZVec anchors
    have : DiscreteTopology L :=
      Commons.Lattice.Discrete.discreteTopology_of_le (n := n) (ℒ := ZVec n) (ℒ' := L) hL_le
    have : DiscreteTopology U := largestMinimizer_discrete hR hL_le
    have : DiscreteTopology Λ :=
      Commons.Lattice.Discrete.discreteTopology_quotLattice
        (ℒ' := U) (ℒ := L) (realSpan U) rfl (largestMinimizer_primitive hR hL_le)
    have : DiscreteTopology A := dualScaled_discrete hR hL_le
    let E := EuclideanSpace ℝ (Fin n)
    let Φ : Matrix (Fin n) (Fin n) ℤ → (Fin n → E) × (Fin n → E) := fun X =>
      (fun i => (realSpan U)ᗮ.starProjection (rowVec (fun j => X i j)),
       fun i => R • (realSpan U).starProjection (rowVec (fun j => X i j)))
    have hΦ_inj : Function.Injective Φ := by
      intro X₁ X₂ hEq
      have h1 := congrArg Prod.fst hEq
      have h2 := congrArg Prod.snd hEq
      ext i j
      exact congrFun (rowVec_injective
        (eq_of_scaled_projections (realSpan U) hR_pos.ne' (congrFun h1 i) (congrFun h2 i))) j
    let c : Fin n → E := fun i => (realSpan U)ᗮ.starProjection (rowVec (fun j => X₀ i j))
    let ℬ : Set (Fin n → E) :=
      {y | (∀ i : Fin n, y i - c i ∈ Λ) ∧ ∑ i : Fin n, ‖y i‖ ^ 2 ≤ (n : ℝ) ^ 2}
    let ℱ := shortSublatticeVectors A b₀ w (R * rowRadius)
    let 𝒢 : Set (Fin n → E) := Set.univ.pi (fun _ : Fin n => ℱ)
    have hrank_Λ := lattice_rank_le Λ
    have hstab_Λ : ∀ M (_hM : M ≤ smulLattice R⁻¹ Λ) [DiscreteTopology M],
        ReverseMinkowski.determinant M ≥ 1 := by
      intro M hM _
      exact scaledQuot_stable hR hL_le M hM
    rcases product_translate_lattice_ncard_le Λ hrank_Λ hR_pos hstab_Λ c ((n : ℝ) ^ 2)
      with ⟨hfin_ℬ, hcard_ℬ⟩
    have hrank_A := lattice_rank_le A
    have hstab_A : ∀ A' (_hA' : A' ≤ A) [DiscreteTopology A'],
      ReverseMinkowski.determinant A' ≥ 1 := by
      intro A' hA' _
      exact dualScaled_stable hR hL_le A' hA'
    rcases small_sublattice_vectors_ncard_le_of_short_vectors A hrank_A hstab_A
      (b₀ := b₀) (w := w) (R_row := R * rowRadius)
      (exists_short_sublattice_vectors A hstab_A)
      with ⟨hfin_ℱ, hcard_ℱ⟩
    have himg_sub : Φ '' realizationSet ⊆ ℬ ×ˢ 𝒢 := by
      rintro _ ⟨X, hX, rfl⟩
      have hanchors := hgreedy X hX
      have hmem_ℬ : (fun i => (realSpan U)ᗮ.starProjection (rowVec (fun j => X i j))) ∈ ℬ :=
        by
        refine ⟨?_, ?_⟩
        · intro i
          exact gram_projection_sub_mem (hgram X hX) (hgram X₀ hX₀) anchors (by
            intro row hrow
            obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hrow
            exact ⟨indices k, (hrows X hX k).symm, (hrows X₀ hX₀ k).symm⟩) (realSpan U) i
        · calc
            ∑ i : Fin n, ‖(realSpan U)ᗮ.starProjection (rowVec (fun j => X i j))‖ ^ 2
                ≤ ∑ i : Fin n, ‖rowVec (fun j => X i j)‖ ^ 2 :=
                  Finset.sum_le_sum (fun i _ => proj_norm_sq_le (realSpan U)ᗮ _)
            _ ≤ (n : ℝ) ^ 2 := hnormSq X hX
      have hmem_𝒢 : (fun i => R • (realSpan U).starProjection (rowVec (fun j => X i j)))
        ∈ 𝒢 := by
        intro i _
        have hstop := greedyAnchors_stopped hR hb₀ hw X i
        dsimp only at hstop
        rw [← hanchors] at hstop
        exact scaledProjection_mem_catalogue hR hL_le _ (hrow X hX i) hstop.1 hstop.2
      exact ⟨hmem_ℬ, hmem_𝒢⟩
    have hfin_𝒢 : 𝒢.Finite := Set.Finite.pi (fun _ => hfin_ℱ)
    have hcard_prod : (ℬ ×ˢ 𝒢).ncard = ℬ.ncard * 𝒢.ncard := Set.ncard_prod
    have hcard_𝒢 : 𝒢.ncard = ℱ.ncard ^ n := by
      have hset : 𝒢 = ↑(Fintype.piFinset fun _ : Fin n => hfin_ℱ.toFinset) := by
        ext f
        rw [Finset.mem_coe, Fintype.mem_piFinset]
        simp only [𝒢, Set.mem_pi, Set.mem_univ, forall_true_left, Set.Finite.mem_toFinset]
        rfl
      have hF : ℱ.ncard = hfin_ℱ.toFinset.card := by
        have h := Set.ncard_coe_finset hfin_ℱ.toFinset
        rwa [hfin_ℱ.coe_toFinset] at h
      rw [hset, Set.ncard_coe_finset, Fintype.card_piFinset, hF]
      simp [Finset.prod_const, Fintype.card_fin]
    have hncard_le : realizationSet.ncard ≤ ℬ.ncard * ℱ.ncard ^ n := by
      calc
        realizationSet.ncard = (Φ '' realizationSet).ncard :=
          (Set.ncard_image_of_injective realizationSet hΦ_inj).symm
        _ ≤ (ℬ ×ˢ 𝒢).ncard := Set.ncard_le_ncard himg_sub (hfin_ℬ.prod hfin_𝒢)
        _ = ℬ.ncard * ℱ.ncard ^ n := by rw [hcard_prod, hcard_𝒢]
    have hncard_real : (realizationSet.ncard : ℝ) ≤ (ℬ.ncard : ℝ) * (ℱ.ncard : ℝ) ^ n := by
      exact_mod_cast hncard_le
    refine hncard_real.trans ?_
    unfold anchorProjectionFactor
    exact mul_le_mul hcard_ℬ (pow_le_pow_left₀ (Nat.cast_nonneg _) hcard_ℱ n)
      (pow_nonneg (Nat.cast_nonneg _) _)
      (mul_nonneg (pow_nonneg (by norm_num) _) (Real.exp_pos _).le)
  · have hEmpty' : realizationSet = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
    rw [hEmpty', Set.ncard_empty, Nat.cast_zero]
    exact anchorProjectionFactor_nonneg n b₀ R w rowRadius

/-- The `n × n` sign realizations of `G` with code `τ` form a finite set with at most
`(3/2)^n exp(π σ² n² / R²) (b₀ C_ball^{b₀} (4 N_row + 2)^{b₀})^n` elements. -/
theorem realizations_ncard_le {n : ℕ} {R w : ℝ} {b₀ : ℕ}
    (hR : 1 < R) (hw : 0 < w) (hb₀ : 1 ≤ b₀)
    (G : Matrix (Fin n) (Fin n) ℤ)
    (τ : SignAnchorCode n (n / b₀ + Nat.floor ((n : ℝ) * Real.log R / w))) :
    let sameCode : Set (Matrix (Fin n) (Fin n) ℤ) :=
      {X | HadamardCount.IsSignMatrix n n X ∧ X * Xᵀ = G ∧
        signAnchorCode R w b₀ hR hw hb₀ X = τ}
    sameCode.Finite ∧ (sameCode.ncard : ℝ) ≤ anchorProjectionFactor n b₀ R w (Real.sqrt n) := by
  dsimp only
  let sameCode : Set (Matrix (Fin n) (Fin n) ℤ) :=
    {X | HadamardCount.IsSignMatrix n n X ∧ X * Xᵀ = G ∧
      signAnchorCode R w b₀ hR hw hb₀ X = τ}
  have hfinite : sameCode.Finite :=
    (signRealizations_finite n n G).subset (fun _ hX => ⟨hX.2.1, hX.1⟩)
  refine ⟨hfinite, fixed_gram_realizations_ncard_le hR hw hb₀ G sameCode
    τ.2.1 (fun k => boolToSignVec (τ.2.2 k)) (fun _ hX => hX.2.1) ?_ ?_ ?_ ?_⟩
  · intro X hX k
    exact row_at_signAnchorCode_eq hR hw hb₀ hX.1 hX.2.2 k
  · intro X hX
    change anchorsOfCode τ = _
    rw [← hX.2.2]
    exact anchorsOfCode_signAnchorCode hR hw hb₀ hX.1
  · intro X hX
    have hnorm (i : Fin n) : ‖rowVec (fun j => X i j)‖ ^ 2 = (n : ℝ) :=
      rowVec_norm_sq_of_sign _ (fun j => hX.1 i j)
    simp [hnorm, Finset.sum_const, Fintype.card_fin, nsmul_eq_mul, pow_two]
  · intro X hX i
    exact Real.le_sqrt_of_sq_le (rowVec_norm_sq_of_sign _ (fun j => hX.1 i j)).le

private theorem large_n_arith_bound {n : ℕ} {b₀ S : ℕ}
    (hn_ge : 1000 ≤ n)
    (hL_ge : 1000 ≤ Real.log ((n : ℝ) + 3))
    (hℓ_ge : 1000 ≤ Real.log (Real.log ((n : ℝ) + 3)))
    (hL_div : 20 * Real.log (Real.log ((n : ℝ) + 3)) ≤ Real.log ((n : ℝ) + 3))
    (hL_rpow : Real.log ((n : ℝ) + 3) ≤ ((n : ℝ) + 3) ^ (1 / 12 : ℝ))
    (hb₀_def : b₀ = Nat.floor (Real.log ((n : ℝ) + 3) /
      (10 * Real.log (Real.log ((n : ℝ) + 3)))))
    (hS_def : S = n / b₀ + Nat.floor ((n : ℝ) * Real.log ((Real.log ((n : ℝ) + 3)) ^ 2) /
      (Real.log ((n : ℝ) + 3) / 10))) :
    let L := Real.log ((n : ℝ) + 3)
    let ℓ := Real.log L
    let R := L ^ 2
    let w := L / 10
    (S + 1 : ℝ) * ((n : ℝ) * (2 : ℝ) ^ n) ^ S *
      anchorProjectionFactor n b₀ R w (Real.sqrt n) ≤
      (2 : ℝ) ^ (1000 * (n : ℝ) ^ 2 * ℓ / L) := by
  have hn_one : (1 : ℝ) ≤ n := by
    exact_mod_cast (show 1 ≤ n by omega)
  exact HadamardCount.CodeCountArithmetic.large_n_arith_bound (Real.sqrt (n : ℝ))
    (Real.sqrt_nonneg _) (Real.sqrt_le_self_iff.mpr (Or.inr hn_one))
    hn_ge hL_ge hℓ_ge hL_div hL_rpow hb₀_def hS_def

/-- For large `n`, every `G` has at most `2^{K n² log log(n + 3) / log(n + 3)}` sign
realizations of size `n × n`: the rate of the sign bound of Theorem 3.3. -/
theorem square_sign_realization_count_le_loglog_large :
    ∃ K : ℝ, 0 < K ∧ ∃ N₀ : ℕ, 4 ≤ N₀ ∧
      ∀ n : ℕ, N₀ ≤ n → ∀ G : Matrix (Fin n) (Fin n) ℤ,
        ((signRealizations n n G).ncard : ℝ) ≤
          (2 : ℝ) ^ (K * (n : ℝ) ^ 2 * Real.log (Real.log ((n : ℝ) + 3)) /
            Real.log ((n : ℝ) + 3)) := by
  obtain ⟨N₁, hN₁⟩ := CodeCountArithmetic.eventuallyLargeOrder
  let N₀ := max 4 N₁
  refine ⟨1000, by norm_num, N₀, le_max_left 4 N₁, fun n hn G => ?_⟩
  rcases hN₁ n (le_trans (le_max_right 4 N₁) hn) with
    ⟨hn_ge, hL_ge, hℓ_ge, hL_div, hL_rpow⟩
  let L : ℝ := Real.log ((n : ℝ) + 3)
  let ℓ : ℝ := Real.log L
  let R : ℝ := L ^ 2
  let w : ℝ := L / 10
  let b₀ : ℕ := Nat.floor (L / (10 * ℓ))
  let S : ℕ := n / b₀ + Nat.floor ((n : ℝ) * Real.log R / w)
  have hL_pos : 0 < L := by linarith
  have hℓ_pos : 0 < ℓ := by linarith
  have hR_gt : 1 < R := by dsimp [R]; nlinarith
  have hw_pos : 0 < w := by dsimp [w]; linarith
  have hb₀_pos : 1 ≤ b₀ := by
    dsimp [b₀]
    apply Nat.le_floor
    rw [le_div_iff₀ (by positivity)]
    push_cast
    linarith
  let sameCode : SignAnchorCode n S → Set (Matrix (Fin n) (Fin n) ℤ) := fun τ =>
    {X | HadamardCount.IsSignMatrix n n X ∧ X * Xᵀ = G ∧
      signAnchorCode R w b₀ hR_gt hw_pos hb₀_pos X = τ}
  have hcov : signRealizations n n G ⊆ ⋃ τ : SignAnchorCode n S, sameCode τ := by
    intro X hX
    exact Set.mem_iUnion.mpr ⟨signAnchorCode R w b₀ hR_gt hw_pos hb₀_pos X,
      ⟨hX.2, hX.1, rfl⟩⟩
  have hncard_union : (signRealizations n n G).ncard ≤
      ∑ τ : SignAnchorCode n S, (sameCode τ).ncard := by
    have hfin_f : ∀ τ, (sameCode τ).Finite := fun τ =>
      (realizations_ncard_le hR_gt hw_pos hb₀_pos G τ).1
    have hle1 := Set.ncard_le_ncard hcov (Set.finite_iUnion hfin_f)
    exact le_trans hle1 (ncard_iUnion_le_sum sameCode hfin_f)
  let F_bd := anchorProjectionFactor n b₀ R w (Real.sqrt n)
  have hsum_bound : ((signRealizations n n G).ncard : ℝ) ≤
      (S + 1 : ℝ) * ((n : ℝ) * (2 : ℝ) ^ n) ^ S * F_bd := by
    have hreal_union : ((signRealizations n n G).ncard : ℝ) ≤
        ∑ τ : SignAnchorCode n S, ((sameCode τ).ncard : ℝ) := by
      exact_mod_cast hncard_union
    have hsum_f : (∑ τ : SignAnchorCode n S, ((sameCode τ).ncard : ℝ)) ≤
        (Fintype.card (SignAnchorCode n S) : ℝ) * F_bd := by
      calc
        (∑ τ : SignAnchorCode n S, ((sameCode τ).ncard : ℝ))
            ≤ ∑ _τ : SignAnchorCode n S, F_bd :=
              Finset.sum_le_sum (fun τ _ => (realizations_ncard_le hR_gt hw_pos hb₀_pos G τ).2)
        _ = (Fintype.card (SignAnchorCode n S) : ℝ) * F_bd := by
              simp [Finset.sum_const]
    have hct := card_signAnchorCode (n := n) (S := S) (by omega)
    have hF_nn : 0 ≤ F_bd := anchorProjectionFactor_nonneg n b₀ R w (Real.sqrt n)
    exact le_trans hreal_union (le_trans hsum_f (mul_le_mul_of_nonneg_right hct hF_nn))
  exact le_trans hsum_bound
    (large_n_arith_bound hn_ge hL_ge hℓ_ge hL_div hL_rpow rfl rfl)

end CodeCount

end HadamardCount.SingleScale
