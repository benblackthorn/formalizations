/-
Copyright (c) 2026 Benedek Blackthorn. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benedek Blackthorn
-/
module

public import HadamardCount.Counting.Multiscale.MultiscaleStages
public import HadamardCount.Counting.SingleScale.StableBallCount
import HadamardCount.Counting.Multiscale.StableLatticeDeterminants
import HadamardCount.Counting.SingleScale.CodeCount

/-!
# Row codes and the count of one stage

A row code (`RowCode`) gives each admissible row an injective code of `n` bits and
squared norm at most `n`. For a matrix with rows in a row code, `multiscaleSkeleton`
records the stage lengths, the anchor indices with their types and the rows
recorded in full. With the skeleton fixed, `projPrefix σ m X` keeps the rows of the
anchors of the stages before `m`. Step 4 of the proof of Theorem 3.1 bounds the
determinant jumps of stage `j + 1` through the two-scale telescope
(`detCount_stage_le`), and Steps 3 and 5 bound the number of prefixes after stage
`j + 1` by the number after stage `j` times a catalogue size for each determinant
jump (`stage_transition_ncard_le`).
-/

public section

namespace HadamardCount.Multiscale

open Module Real Matrix
open ReverseMinkowski
open Submission.QuotientLattice
open SingleScale
open scoped Real BigOperators InnerProductSpace RealInnerProductSpace HadamardCount.SingleScale

section MultiscalePrefixes

/-! ## Row codes

The count needs two facts about the rows of a matrix: each row has an
injective code of `n` bits, and its squared norm is at most `n`. A `RowCode` holds both.
`signRowCode` gives sign rows; `HadamardCount.Counting.IntegerCode` gives
integer rows with a self-delimiting code. -/

/-- A class of integer rows of each length `n`, with an injective `n`-bit code and
squared norm at most `n`. -/
class RowCode (n : ℕ) where
  /-- Predicate selecting the integer rows admitted by the code. -/
  ok : (Fin n → ℤ) → Prop
  /-- Bit-string encoder sending an admitted integer row to `n` bits. -/
  encode : (Fin n → ℤ) → Fin n → Bool
  /-- Decoder recovering an admitted integer row from its `n`-bit encoding. -/
  decode : (Fin n → Bool) → Fin n → ℤ
  roundtrip : ∀ (x : Fin n → ℤ), ok x → decode (encode x) = x
  norm_le : ∀ (x : Fin n → ℤ), ok x → ‖rowVec x‖ ^ 2 ≤ (n : ℝ)

/-- Every row of `X` is in the row code. -/
@[expose]
def RowsInCode {n : ℕ} [RowCode n] (X : Matrix (Fin n) (Fin n) ℤ) : Prop :=
  ∀ i, RowCode.ok (X i)

/-- The realizations of `G` with every row in the row code. -/
@[expose]
def codeRealizations (n : ℕ) [RowCode n] (G : Matrix (Fin n) (Fin n) ℤ) :
    Set (Matrix (Fin n) (Fin n) ℤ) :=
  {X | RowsInCode X ∧ X * Xᵀ = G}

/-- The number of realizations of `G` with every row in the row code. -/
@[expose]
noncomputable def codeCount (n : ℕ) [RowCode n] (G : Matrix (Fin n) (Fin n) ℤ) : ℕ :=
  (codeRealizations n G).ncard

theorem codeCount_eq_ncard (n : ℕ) [RowCode n] (G : Matrix (Fin n) (Fin n) ℤ) :
    codeCount n G = (codeRealizations n G).ncard := rfl

theorem finite_codeRealizations (n : ℕ) [RowCode n] (G : Matrix (Fin n) (Fin n) ℤ) :
    (codeRealizations n G).Finite := by
  have hinj : Set.InjOn (fun X : Matrix (Fin n) (Fin n) ℤ => fun i => RowCode.encode (X i))
      (codeRealizations n G) := by
    intro A hA B hB heq
    funext i
    have he := congrArg (fun v : Fin n → Fin n → Bool => RowCode.decode (v i)) heq
    simpa only [RowCode.roundtrip _ (hA.1 i), RowCode.roundtrip _ (hB.1 i)] using he
  exact Set.Finite.of_finite_image (Set.toFinite _) hinj

/-- The skeleton of the code of `X`: the stage lengths, the anchor indices with their
types, and the row codes of the anchors of stage `0` and of the rank jumps. -/
@[expose]
noncomputable def multiscaleSkeleton {n T k₀ : ℕ} [RowCode n] (hn : 2 ≤ n)
    (hk₀ : 1 ≤ k₀)
    (X : Matrix (Fin n) (Fin n) ℤ) : MultiscaleSkeleton n T (rCap n T k₀) :=
  let st := multiscaleStages n k₀ X T
  have hinv := multiscaleStages_invariants hn hk₀ X T
  have hle_st : st.1.length ≤ n := hinv.2.1
  have hlen_B : st.2.1.length = st.1.length := hinv.2.2.1
  have hlen_L : st.2.2.length = T + 1 := hinv.2.2.2.1
  have hsum_L : st.2.2.sum = st.1.length := hinv.2.2.2.2.1
  let len0 := st.2.2[0]'(by omega)
  let anchorIdxs := (List.range st.1.length).filter (fun k => decide (k < len0) ∨ st.2.1[k]!)
  have hraw_le : anchorIdxs.length ≤ rCap n T k₀ := anchorRows_length_le_rCap (T := T) hn hk₀ X
  (fun t => ⟨st.2.2[t.val]'(by omega), by
      have hlt : st.2.2[t.val]'(by omega) ≤ st.2.2.sum :=
        List.le_sum_of_mem (List.getElem_mem (by omega))
      omega⟩,
   ⟨⟨st.1.length, by omega⟩,
     (fun k => st.1[k.val]'k.isLt,
      fun k => st.2.1[k.val]'(by have hk_lt : k.val < st.1.length := k.isLt; omega))⟩,
   ⟨⟨anchorIdxs.length, by omega⟩,
     fun r => RowCode.encode (fun j => X (st.1[anchorIdxs[r.val]'r.isLt]'(by
       have hmem : anchorIdxs[r.val]'r.isLt ∈ List.range st.1.length :=
         (List.mem_filter.mp (List.getElem_mem r.isLt)).1
       exact List.mem_range.mp hmem)) j)⟩)

/-! ## Prefixes stage by stage -/

/-- The number of anchors of the stages before `m`. -/
@[expose]
def prefixCount {n T R_cap : ℕ} (σ : MultiscaleSkeleton n T R_cap) (m : ℕ) : ℕ :=
  ∑ t ∈ Finset.univ.filter (fun t : Fin (T + 1) => t.val < m), (σ.1 t).val

theorem prefixCount_zero {n T R_cap : ℕ} (σ : MultiscaleSkeleton n T R_cap) :
    prefixCount σ 0 = 0 := by
  unfold prefixCount
  simp

theorem prefixCount_succ {n T R_cap : ℕ} (σ : MultiscaleSkeleton n T R_cap) (j : Fin (T + 1)) :
    prefixCount σ (j.val + 1) = prefixCount σ j.val + (σ.1 j).val := by
  unfold prefixCount
  have hsplit : Finset.univ.filter (fun s : Fin (T + 1) => s.val < j.val + 1) =
      insert j (Finset.univ.filter (fun s : Fin (T + 1) => s.val < j.val)) := by
    ext s
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
    omega
  rw [hsplit, Finset.sum_insert]
  · ring
  · simp

/-- The rows of `X` at the anchors of the stages before `m`, and `none` at every other
index. -/
@[expose]
def projPrefix {n T R_cap : ℕ} (σ : MultiscaleSkeleton n T R_cap) (m : ℕ)
    (X : Matrix (Fin n) (Fin n) ℤ) : Fin n → Option (Fin n → ℤ) :=
  fun i =>
    if ∃ k : Fin σ.2.1.1.val, k.val < prefixCount σ m ∧ σ.2.1.2.1 k = i then
      some (fun j => X i j)
    else none

/-- The positions of the determinant jumps of stage `j + 1`. -/
@[expose]
def detPositions {n T R_cap : ℕ} (σ : MultiscaleSkeleton n T R_cap) (j : Fin T) :
    Finset (Fin σ.2.1.1.val) :=
  Finset.univ.filter (fun k =>
    prefixCount σ (j.val + 1) ≤ k.val ∧ k.val < prefixCount σ (j.val + 2) ∧
      σ.2.1.2.2 k = false)

/-- The number of determinant jumps of stage `j + 1`. -/
@[expose]
def detCount {n T R_cap : ℕ} (σ : MultiscaleSkeleton n T R_cap) (j : Fin T) : ℕ :=
  (detPositions σ j).card

private theorem prefixCount_multiscaleSkeleton {n T k₀ : ℕ} [RowCode n] (hn : 2 ≤ n)
    (hk₀ : 1 ≤ k₀)
    (X : Matrix (Fin n) (Fin n) ℤ) {m : ℕ} (hm : m ≤ T + 1) :
    let st := multiscaleStages n k₀ X T
    prefixCount (multiscaleSkeleton (T := T) hn hk₀ X) m = (st.2.2.take m).sum := by
  have hinv := multiscaleStages_invariants hn hk₀ X T
  rcases hinv with ⟨_, _, _, hlen_lens, _, _, _⟩
  induction m with
  | zero =>
    simp [prefixCount_zero]
  | succ m ih =>
    let t : Fin (T + 1) := ⟨m, by omega⟩
    rw [show m + 1 = t.val + 1 from rfl, prefixCount_succ, ih (by omega)]
    have htake : (multiscaleStages n k₀ X T).2.2.take (m + 1) =
        (multiscaleStages n k₀ X T).2.2.take m ++
          [(multiscaleStages n k₀ X T).2.2[m]'(by omega)] := by
      rw [List.take_add_one, List.getElem?_eq_getElem (by omega), Option.toList_some]
    change (List.take m (multiscaleStages n k₀ X T).2.2).sum + (multiscaleStages n k₀ X
      T).2.2[m]'(by omega) =
      (List.take (m + 1) (multiscaleStages n k₀ X T).2.2).sum
    rw [htake, List.sum_append, List.sum_singleton]

/-- The positions of the anchors recorded in full: those of stage `0` and the rank
jumps. -/
@[expose]
def anchorIdxsOf {n T R_cap : ℕ} (σ : MultiscaleSkeleton n T R_cap) : List ℕ :=
  (List.range σ.2.1.1.val).filter (fun m =>
    if hm : m < σ.2.1.1.val then
      decide (m < (σ.1 ⟨0, Nat.zero_lt_succ T⟩).val) ∨ σ.2.1.2.2 ⟨m, hm⟩
    else false)

/-- For a matrix with rows in the row code, decoding the stored code of an anchor of
stage `0` or of a rank jump recovers its row. -/
theorem stage_anchor_row_det {n T k₀ : ℕ} [RowCode n] (hn : 2 ≤ n) (hk₀ : 1 ≤ k₀)
    {X : Matrix (Fin n) (Fin n) ℤ} (hsign : RowsInCode X)
    {σ : MultiscaleSkeleton n T (rCap n T k₀)}
    (hσ : multiscaleSkeleton hn hk₀ X = σ)
    (k : Fin σ.2.1.1.val)
    (hraw : k.val < (σ.1 ⟨0, Nat.zero_lt_succ T⟩).val ∨ σ.2.1.2.2 k = true) :
    ∃ r : Fin σ.2.2.1.val,
      r.val = (anchorIdxsOf σ).idxOf k.val ∧
      RowCode.decode (σ.2.2.2 r) = (fun j => X (σ.2.1.2.1 k) j) := by
  subst hσ
  let st := multiscaleStages n k₀ X T
  have hinv := multiscaleStages_invariants hn hk₀ X T
  have hlen_B : st.2.1.length = st.1.length := hinv.2.2.1
  have hlen_L : st.2.2.length = T + 1 := hinv.2.2.2.1
  let len0 := st.2.2[0]'(by omega)
  let anchorIdxs := (List.range st.1.length).filter (fun m => decide (m < len0) ∨ st.2.1[m]!)
  have hraw_eq : anchorIdxs = anchorIdxsOf (multiscaleSkeleton (T := T) hn hk₀ X) := by
    dsimp only [anchorIdxs, anchorIdxsOf, multiscaleSkeleton]
    refine List.filter_congr (fun m hm => ?_)
    have hm_lt : m < st.1.length := List.mem_range.mp hm
    have hmB : m < st.2.1.length := by omega
    have hbit : st.2.1[m]! = st.2.1[m]'hmB := by
      simp [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hmB]
    simp only [hbit]
    rw [dite_eq_left hm_lt]
  have hk_in : k.val ∈ anchorIdxs := by
    rw [List.mem_filter, List.mem_range]
    have hk_len : k.val < st.1.length := k.isLt
    refine ⟨hk_len, ?_⟩
    have hkB : k.val < st.2.1.length := by omega
    have hbit : st.2.1[k.val]! = st.2.1[k.val]'hkB := by
      simp [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hkB]
    rw [hbit]
    simp only [decide_eq_true_eq]
    rcases hraw with hlt | hbt
    · exact Or.inl hlt
    · exact Or.inr hbt
  have hr_lt : (anchorIdxsOf (multiscaleSkeleton (T :=
    T) hn hk₀ X)).idxOf k.val < anchorIdxs.length :=
    by
    have hidx_raw : (anchorIdxsOf (multiscaleSkeleton (T := T) hn hk₀ X)).idxOf k.val <
        (anchorIdxsOf (multiscaleSkeleton (T := T) hn hk₀ X)).length :=
      List.idxOf_lt_length_of_mem (hraw_eq ▸ hk_in)
    simpa only [← hraw_eq] using hidx_raw
  have hr_get : anchorIdxs[(anchorIdxsOf (multiscaleSkeleton (T :=
    T) hn hk₀ X)).idxOf k.val]'hr_lt =
    k.val := by
    have hmem' : k.val ∈ anchorIdxsOf (multiscaleSkeleton (T := T) hn hk₀ X) := hraw_eq ▸ hk_in
    have hidx_raw : (anchorIdxsOf (multiscaleSkeleton (T := T) hn hk₀ X)).idxOf k.val <
        (anchorIdxsOf (multiscaleSkeleton (T := T) hn hk₀ X)).length :=
      List.idxOf_lt_length_of_mem hmem'
    have hget' : (anchorIdxsOf (multiscaleSkeleton (T :=
      T) hn hk₀ X))[(anchorIdxsOf (multiscaleSkeleton (T := T) hn hk₀ X)).idxOf k.val]'hidx_raw =
        k.val := List.getElem_idxOf hidx_raw
    have hopt : (some (anchorIdxs[(anchorIdxsOf (multiscaleSkeleton (T :=
      T) hn hk₀ X)).idxOf k.val]'hr_lt) : Option ℕ) =
        some k.val := by
      have hopt_raw : anchorIdxs[(anchorIdxsOf (multiscaleSkeleton (T :=
        T) hn hk₀ X)).idxOf k.val]? =
          (anchorIdxsOf (multiscaleSkeleton (T :=
            T) hn hk₀ X))[(anchorIdxsOf (multiscaleSkeleton (T :=
            T) hn hk₀ X)).idxOf k.val]? :=
        congrArg (fun l => l[(anchorIdxsOf (multiscaleSkeleton (T := T) hn hk₀ X)).idxOf k.val]?)
          hraw_eq
      rw [← List.getElem?_eq_getElem hr_lt, hopt_raw, List.getElem?_eq_getElem hidx_raw, hget']
    exact Option.some.inj hopt
  refine ⟨⟨(anchorIdxsOf (multiscaleSkeleton (T := T) hn hk₀ X)).idxOf k.val, hr_lt⟩, rfl,
    ?_⟩
  dsimp only [multiscaleSkeleton]
  rw [RowCode.roundtrip _ (hsign _)]
  ext j
  congr 2

/-- Stage `j + 1` has at most `100 (n log 2 / log n) 2^{(j+1)/2}` determinant jumps. -/
theorem detCount_stage_le {n T k₀ : ℕ} [RowCode n] (hn : 2 ≤ n) (hk₀ : 1 ≤ k₀)
    {X : Matrix (Fin n) (Fin n) ℤ}
    {σ : MultiscaleSkeleton n T (rCap n T k₀)}
    (hσ : multiscaleSkeleton hn hk₀ X = σ) (j : Fin T) :
    (detCount σ j : ℝ) ≤
      100 * ((n : ℝ) * Real.log 2 / Real.log (n : ℝ)) * (Real.sqrt 2) ^ (j.val + 1) := by
  subst hσ
  have hinvT := multiscaleStages_invariants hn hk₀ X T
  have hinv_t := multiscaleStages_invariants hn hk₀ X j.val
  have hinv_t1 := multiscaleStages_invariants hn hk₀ X (j.val + 1)
  have hwt1 : 0 < wThresh n (j.val + 1) := by
    have hlog : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    linarith [wThresh_ge_log_div_twenty hn (j.val + 1)]
  let prev := multiscaleStages n k₀ X j.val
  have hpref_sc := greedyStageAux_prefix_and_nodup (dyadicR_gt_one (j.val + 1)) hk₀ hwt1 X
    prev.1 prev.2.1 hinv_t.1 hinv_t.2.2.1 n
  rcases hpref_sc with ⟨⟨extI, extB, hI, hB, hEB⟩, _, _, _⟩
  have hsc := greedyStageAux_step_counts (dyadicR_gt_one (j.val + 1)) hk₀ hwt1 X
    prev.1 prev.2.1 hinv_t.1 hinv_t.2.2.1 n
  dsimp only [multiscaleStages] at hsc
  rcases hsc with ⟨hlen_ext, _, _, hstep_spec⟩
  have htake_t := hinvT.2.2.2.2.2.2 j.val (Nat.le_of_lt j.isLt)
  have htake_t1 := hinvT.2.2.2.2.2.2 (j.val + 1) (Nat.succ_le_of_lt j.isLt)
  let σ := multiscaleSkeleton (T := T) hn hk₀ X
  have hp_t : prefixCount σ (j.val + 1) = prev.1.length := by
    rw [prefixCount_multiscaleSkeleton hn hk₀ X (by omega : j.val + 1 ≤ T + 1)]
    have hlen_eq : (multiscaleStages n k₀ X T).1.take ((multiscaleStages n k₀ X T).2.2.take
      (j.val + 1)).sum =
        prev.1 := htake_t.1
    have hsum_le : ((multiscaleStages n k₀ X T).2.2.take (j.val + 1)).sum ≤
        (multiscaleStages n k₀ X T).1.length := by
      rw [← hinvT.2.2.2.2.1]
      exact list_take_sum_le _ _
    have hlen_tk := congrArg List.length hlen_eq
    rw [List.length_take, min_eq_left hsum_le] at hlen_tk
    exact hlen_tk
  have hp_t1 : prefixCount σ (j.val + 2) = prev.1.length + extI.length := by
    rw [prefixCount_multiscaleSkeleton hn hk₀ X (by omega : j.val + 2 ≤ T + 1)]
    have hlen_eq : (multiscaleStages n k₀ X T).1.take ((multiscaleStages n k₀ X T).2.2.take
      (j.val + 2)).sum =
        (multiscaleStages n k₀ X (j.val + 1)).1 := htake_t1.1
    have hsum_le : ((multiscaleStages n k₀ X T).2.2.take (j.val + 2)).sum ≤
        (multiscaleStages n k₀ X T).1.length := by
      rw [← hinvT.2.2.2.2.1]
      exact list_take_sum_le _ _
    have hlen_tk := congrArg List.length hlen_eq
    rw [List.length_take, min_eq_left hsum_le] at hlen_tk
    rw [hlen_tk]
    dsimp only [multiscaleStages]
    rw [hI, List.length_append]
  let L_t := anchorLattice (prev.1.map (fun i col => X i col))
  let xs : List (Fin n → ℤ) := extI.map (fun i col => X i col)
  have hxs_len : xs.length = extI.length := List.length_map _
  let goodJ := (Finset.univ : Finset (Fin xs.length)).filter (fun col =>
    wThresh n (j.val + 1) - wThresh n j.val <
      potentialRise (2 * dyadicR j.val) (stepChain L_t (xs.take col.val)) xs[col] (by
        have h := dyadicR_gt_one j.val; linarith) (stepChain_le (L_W_le_ZVec _) _) -
      potentialRise (dyadicR j.val) (stepChain L_t (xs.take col.val)) xs[col] (dyadicR_gt_one j.val)
        (stepChain_le (L_W_le_ZVec _) _))
  let φ : Fin σ.2.1.1.val → Option (Fin xs.length) := fun k =>
    if h : prefixCount σ (j.val + 1) ≤ k.val ∧ k.val < prefixCount σ (j.val + 2) then
      some ⟨k.val - prefixCount σ (j.val + 1), by omega⟩
    else none
  have hmap_card : detCount σ j ≤ goodJ.card := by
    have hcard_opt : (detPositions σ j).card ≤ (goodJ.image some).card := by
      refine Finset.card_le_card_of_injOn φ ?_ ?_
      · intro k hk
        rw [Finset.mem_coe, Finset.mem_image]
        rw [Finset.mem_coe, detPositions, Finset.mem_filter] at hk
        rcases hk with ⟨_, hlo, hhi, hbf⟩
        let m : ℕ := k.val - prefixCount σ (j.val + 1)
        have hm_lt : m < extI.length := by omega
        let col : Fin xs.length := ⟨m, by omega⟩
        refine ⟨col, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
        · have hL_k_eq : stepChain L_t (xs.take m) =
              anchorLattice ((prev.1 ++ extI.take m).map (fun i col => X i col)) := by
            dsimp [xs]
            rw [← List.map_take]
            have hstep_fold : ∀ l : List (Fin n → ℤ),
                stepChain L_t l = anchorLattice (prev.1.map (fun i col => X i col) ++ l) := by
              intro l
              induction l using List.reverseRecOn with
              | nil => simp [stepChain, L_t]
              | append_singleton ys y ih_y =>
                rw [stepChain_append_singleton, ih_y, ← List.append_assoc,
                  SingleScale.L_W_append]
            rw [hstep_fold, List.map_append]
          have hdropB : (greedyStageAux (dyadicR (j.val + 1)) (wThresh n (j.val + 1))
              (dyadicR_gt_one (j.val + 1)) k₀ X prev.1 prev.2.1 n).2.drop prev.2.1.length =
                extB := by
            rw [hB]; simp
          have hdropI : (greedyStageAux (dyadicR (j.val + 1)) (wThresh n (j.val + 1))
              (dyadicR_gt_one (j.val + 1)) k₀ X prev.1 prev.2.1 n).1.drop prev.1.length = extI :=
                by
            rw [hI]; simp
          have hspec_m := hstep_spec ⟨m, by rw [hdropI]; exact hm_lt⟩
          dsimp only at hspec_m
          rw [Fin.getElem_fin] at hspec_m
          have hdrop_take : ((greedyStageAux (dyadicR (j.val + 1)) (wThresh n (j.val + 1))
              (dyadicR_gt_one (j.val + 1)) k₀ X prev.1 prev.2.1 n).1.drop prev.1.length).take m =
              extI.take m := congrArg (fun l => l.take m) hdropI
          have hdrop_getI : ((greedyStageAux (dyadicR (j.val + 1)) (wThresh n (j.val + 1))
              (dyadicR_gt_one (j.val + 1)) k₀ X prev.1 prev.2.1 n).1.drop prev.1.length)[m]'(by
                rw [hdropI]; exact hm_lt) = extI[m]'hm_lt := by
            apply Option.some.inj
            rw [← List.getElem?_eq_getElem (by rw [hdropI]; exact hm_lt),
              hdropI, List.getElem?_eq_getElem hm_lt]
          have hdrop_getB : ((greedyStageAux (dyadicR (j.val + 1)) (wThresh n (j.val + 1))
              (dyadicR_gt_one (j.val + 1)) k₀ X prev.1 prev.2.1 n).2.drop prev.2.1.length)[m]! =
              extB[m]! := congrArg (fun l => l[m]!) hdropB
          rw [hdrop_take, hdrop_getI, hdrop_getB] at hspec_m
          have hk_take : k.val < (multiscaleStages n k₀ X (j.val + 1)).2.1.length := by
            have hlen1 : (multiscaleStages n k₀ X (j.val + 1)).2.1.length =
              prev.1.length + extI.length := by
              dsimp [multiscaleStages]
              rw [hB, List.length_append, hinv_t.2.2.1, ← hEB]
            omega
          have hk_B : extB[m]'(by omega) = false := by
            have h1 : σ.2.1.2.2 k = (multiscaleStages n k₀ X T).2.1[k.val]'(by
                have hlenT := hinvT.2.2.1; exact hlenT ▸ k.isLt) := rfl
            have h2 : (multiscaleStages n k₀ X T).2.1[k.val]'(by
                have hlenT := hinvT.2.2.1; exact hlenT ▸ k.isLt) =
                (multiscaleStages n k₀ X (j.val + 1)).2.1[k.val]'hk_take := by
              have htk := htake_t1.2.1
              simp [← htk]
            have h3 : (multiscaleStages n k₀ X (j.val + 1)).2.1 = prev.2.1 ++ extB := hB
            rw [hbf] at h1
            have hprev_le_k : prev.1.length ≤ k.val := hp_t ▸ hlo
            have hk_app : k.val < (prev.2.1 ++ extB).length := by rw [← h3]; exact hk_take
            have hget_opt : (some ((multiscaleStages n k₀ X (j.val + 1)).2.1[k.val]'hk_take) :
              Option Bool) =
                some (extB[m]'(by omega)) := by
              have hopt3 : ((multiscaleStages n k₀ X (j.val + 1)).2.1)[k.val]? =
                (prev.2.1 ++ extB)[k.val]? :=
                congrArg (fun l => l[k.val]?) h3
              rw [← List.getElem?_eq_getElem hk_take, hopt3, List.getElem?_eq_getElem hk_app,
                List.getElem_append_right (by rw [hinv_t.2.2.1]; exact hprev_le_k)]
              congr 2
              dsimp only [m]
              rw [hinv_t.2.2.1, hp_t]
            exact ((Option.some.inj hget_opt).symm).trans (h2.symm.trans h1.symm)
          have hk_B! : extB[m]! = false := by
            simp [List.getElem!_eq_getElem?_getD,
              List.getElem?_eq_getElem (by omega : m < extB.length), hk_B]
          have hgt_t1 := hspec_m.2 hk_B!
          have hxs_m : xs[col] = (fun r => X (extI[m]'hm_lt) r) := by
            simp [xs, col]
          have hR_succ : dyadicR (j.val + 1) = 2 * dyadicR j.val := dyadicR_succ j.val
          have hd_eq1 : potentialRise (2 * dyadicR j.val) (stepChain L_t (xs.take col.val))
                xs[col] (by have h := dyadicR_gt_one j.val; linarith)
                (stepChain_le (L_W_le_ZVec _) _) =
              potentialRise (dyadicR (j.val +
                1)) (anchorLattice ((prev.1 ++ extI.take m).map (fun i r => X i r)))
                (fun r => X (extI[m]'hm_lt) r) (dyadicR_gt_one (j.val + 1)) (L_W_le_ZVec _) := by
            have h1 := potentialRise_eq_of_eq (dyadicR_gt_one (j.val + 1))
              (stepChain_le (L_W_le_ZVec _) (xs.take m)) (L_W_le_ZVec _) hL_k_eq
              (fun r => X (extI[m]'hm_lt) r)
            rw [hxs_m]
            refine Eq.trans ?_ h1
            dsimp only [col, L_t]
            simp only [hR_succ]
          have hprim_sub := L_W_primitive_of_subset (a₁ := prev.1.map (fun i r => X i r))
            (a₂ := (prev.1 ++ extI.take m).map (fun i r => X i r))
            (fun x hx => by
              simp only [List.mem_map, List.mem_append] at hx ⊢
              rcases hx with ⟨a, ha, rfl⟩
              exact ⟨a, Or.inl ha, rfl⟩)
          have hanti := potentialRise_anti_anchor (dyadicR_gt_one j.val)
            (L_W_le_ZVec _) hprim_sub.1 hprim_sub.2
            (fun r => X (extI[m]'hm_lt) r)
          have hstop_t := stageStep_none_spec (dyadicR_gt_one j.val) X prev.1 hinv_t.2.2.2.2.2.1
            (extI[m]'hm_lt)
          have hd_eq0 : potentialRise (dyadicR j.val) (stepChain L_t (xs.take col.val))
                xs[col] (dyadicR_gt_one j.val)
                (stepChain_le (L_W_le_ZVec _) _) ≤ wThresh n j.val := by
            have h1 := potentialRise_eq_of_eq (dyadicR_gt_one j.val)
              (stepChain_le (L_W_le_ZVec _) (xs.take m)) (L_W_le_ZVec _) hL_k_eq
              (fun r => X (extI[m]'hm_lt) r)
            rw [hxs_m]
            change potentialRise (dyadicR j.val) (stepChain L_t (xs.take m)) _ _ _ ≤ _
            rw [h1]
            exact le_trans hanti hstop_t.2
          rw [hd_eq1]
          linarith
        · dsimp only [φ]
          rw [dite_eq_left ⟨hlo, hhi⟩]
      · intro k₁ hk₁ k₂ hk₂ hEq
        rw [Finset.mem_coe, detPositions, Finset.mem_filter] at hk₁ hk₂
        dsimp only [φ] at hEq
        rw [dite_eq_left ⟨hk₁.2.1, hk₁.2.2.1⟩, dite_eq_left ⟨hk₂.2.1, hk₂.2.2.1⟩,
          Option.some.injEq] at hEq
        have hval := congrArg Fin.val hEq
        dsimp only at hval
        ext
        omega
    simpa [detCount, Finset.card_image_of_injective _ (Option.some_injective _)] using hcard_opt
  -- Sum the differences of the potential rises at scales `2R` and `R` over `xs`.
  have hsum_le := sum_potentialRise_diff_le (dyadicR_gt_one j.val)
    (L_W_le_ZVec (prev.1.map (fun i col => X i col))) xs
  have hdiff_nn : ∀ col : Fin xs.length, 0 ≤
      potentialRise (2 * dyadicR j.val) (stepChain L_t (xs.take col.val)) xs[col] (by
        have h := dyadicR_gt_one j.val; linarith) (stepChain_le (L_W_le_ZVec _) _) -
      potentialRise (dyadicR j.val) (stepChain L_t (xs.take col.val)) xs[col] (dyadicR_gt_one j.val)
        (stepChain_le (L_W_le_ZVec _) _) := by
    intro col
    have hm := potentialRise_mono_scale (dyadicR_gt_one j.val)
      (by have h := dyadicR_gt_one j.val; linarith : dyadicR j.val ≤ 2 * dyadicR j.val)
      (L := stepChain L_t (xs.take col.val))
      (stepChain_le (L_W_le_ZVec _) (xs.take col.val)) xs[col]
    linarith
  have hsum_good : (goodJ.card : ℝ) * (wThresh n (j.val + 1) - wThresh n j.val) ≤
      (n : ℝ) * Real.log 2 := by
    calc
      (goodJ.card : ℝ) * (wThresh n (j.val + 1) - wThresh n j.val)
          = ∑ _j ∈ goodJ, (wThresh n (j.val + 1) - wThresh n j.val) := by
            rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ col ∈ goodJ,
        (potentialRise (2 * dyadicR j.val) (stepChain L_t (xs.take col.val)) xs[col] (by
              have h := dyadicR_gt_one j.val; linarith) (stepChain_le (L_W_le_ZVec _) _) -
            potentialRise (dyadicR j.val) (stepChain L_t (xs.take col.val)) xs[col]
              (dyadicR_gt_one j.val)
              (stepChain_le (L_W_le_ZVec _) _)) := by
            refine Finset.sum_le_sum (fun col hj => ?_)
            exact (Finset.mem_filter.mp hj).2.le
      _ ≤ ∑ col : Fin xs.length,
        (potentialRise (2 * dyadicR j.val) (stepChain L_t (xs.take col.val)) xs[col] (by
              have h := dyadicR_gt_one j.val; linarith) (stepChain_le (L_W_le_ZVec _) _) -
            potentialRise (dyadicR j.val) (stepChain L_t (xs.take col.val)) xs[col]
              (dyadicR_gt_one j.val)
              (stepChain_le (L_W_le_ZVec _) _)) := by
            exact Finset.sum_le_univ_sum_of_nonneg hdiff_nn
      _ ≤ (n : ℝ) * Real.log 2 := hsum_le
  have hdiff_eq := wThresh_diff n j.val
  have hlogn : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hdet_real : (detCount σ j : ℝ) ≤ (goodJ.card : ℝ) := by exact_mod_cast hmap_card
  have hgap_pos : 0 < (Real.log (n : ℝ) / 100) * (Real.sqrt 2)⁻¹ ^ (j.val + 1) := by positivity
  have h1 : (detCount σ j : ℝ) * ((Real.log (n : ℝ) / 100) * (Real.sqrt 2)⁻¹ ^
    (j.val + 1)) ≤
      (n : ℝ) * Real.log 2 := by
    calc
      (detCount σ j : ℝ) * ((Real.log (n : ℝ) / 100) * (Real.sqrt 2)⁻¹ ^ (j.val + 1))
          ≤ (goodJ.card : ℝ) * (wThresh n (j.val + 1) - wThresh n j.val) := by
            rw [← hdiff_eq]
            exact mul_le_mul_of_nonneg_right hdet_real (hdiff_eq ▸ hgap_pos.le)
      _ ≤ (n : ℝ) * Real.log 2 := hsum_good
  have h2 := (le_div_iff₀ hgap_pos).mpr h1
  refine le_trans h2 (le_of_eq ?_)
  have hsq2 : (Real.sqrt 2) ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  rw [inv_pow]
  field_simp [hlogn.ne', pow_ne_zero (j.val + 1) hsq2]

/-- The stages after stage `0` have at most `n` determinant jumps in total. -/
theorem sum_detCount_le {n T R_cap : ℕ} (σ : MultiscaleSkeleton n T R_cap) :
    (∑ t : Fin T, detCount σ t) ≤ n := by
  have hdisj : ∀ t₁ t₂ : Fin T, t₁ ≠ t₂ → Disjoint (detPositions σ t₁)
    (detPositions σ t₂) := by
    intro t₁ t₂ hne
    rw [Finset.disjoint_left]
    intro k hk₁ hk₂
    rw [detPositions, Finset.mem_filter] at hk₁ hk₂
    have hlt : t₁.val < t₂.val ∨ t₂.val < t₁.val := by omega
    rcases hlt with h | h
    · have hmono : prefixCount σ (t₁.val + 2) ≤ prefixCount σ (t₂.val + 1) := by
        unfold prefixCount
        refine Finset.sum_le_sum_of_subset (fun s hs => ?_)
        rw [Finset.mem_filter] at hs ⊢
        exact ⟨hs.1, by omega⟩
      omega
    · have hmono : prefixCount σ (t₂.val + 2) ≤ prefixCount σ (t₁.val + 1) := by
        unfold prefixCount
        refine Finset.sum_le_sum_of_subset (fun s hs => ?_)
        rw [Finset.mem_filter] at hs ⊢
        exact ⟨hs.1, by omega⟩
      omega
  have hunion : (Finset.univ : Finset (Fin T)).biUnion (detPositions σ) ⊆ Finset.univ :=
    Finset.subset_univ _
  calc
    (∑ t : Fin T, detCount σ t) =
      ((Finset.univ : Finset (Fin T)).biUnion (detPositions σ)).card := by
      rw [Finset.card_biUnion (fun t₁ _ t₂ _ h => hdisj t₁ t₂ h)]
      rfl
    _ ≤ Fintype.card (Fin σ.2.1.1.val) := Finset.card_le_univ _
    _ = σ.2.1.1.val := Fintype.card_fin _
    _ ≤ n := Nat.le_of_lt_succ σ.2.1.1.isLt

/-! ## The count of one stage, from `scaledStable_translate_ball_log` and
    `small_sublattice_vectors_ncard_le_of_short_vectors` -/

/-- The bound `exp((11 + 128π / log 2) (n / R) log(3R))` on the choices of the projection
of a row orthogonal to `U` (`scaledStable_translate_ball_log` with `A = 1`, `D = R`). -/
@[expose]
noncomputable def translateBound (n : ℕ) (R : ℝ) : ℝ :=
  Real.exp ((1 + (10 + 128 * Real.pi / Real.log 2) * 1) * ((n : ℝ) / R) * Real.log (3 * R))

/-- The bound `k₀ C_ball^{k₀} (4 N_row + 2)^{k₀}` of
`small_sublattice_vectors_ncard_le_of_short_vectors` on the choices of the part of a row in
`U`, with `C_ball = (3/2) exp(π σ² (33 e^w √k₀)²)`, `σ = 10 (log n + 2)` and
`N_row = ⌈R √n⌉ + 1`. -/
@[expose]
noncomputable def dualBound (n k₀ : ℕ) (w R : ℝ) : ℝ :=
  let σ : ℝ := 10 * (Real.log (n : ℝ) + 2)
  let spanRadius : ℝ := 33 * Real.exp w * Real.sqrt (k₀ : ℝ)
  let C_ball : ℝ := (3 / 2 : ℝ) * Real.exp (Real.pi * σ ^ 2 * spanRadius ^ 2)
  let N_row : ℕ := Nat.ceil (R * Real.sqrt (n : ℝ)) + 1
  (k₀ : ℝ) * C_ball ^ k₀ * ((4 * N_row + 2 : ℕ) : ℝ) ^ k₀

/-- A translate of the quotient lattice on a ball of radius `√n` has at most
`translateBound n R` points. -/
theorem translate_catalogue_finite_and_bound {n : ℕ} (hn : 1 ≤ n) {R : ℝ} (hR : 1 < R)
    {L : Submodule ℤ (EuclideanSpace ℝ (Fin n))} (hL : L ≤ ZVec n)
    (c : EuclideanSpace ℝ (Fin n)) :
    let Q := quotLattice L (realSpan (largestMinimizer R L))
    let B : Set (EuclideanSpace ℝ (Fin n)) :=
      {y | y - c ∈ Q} ∩ Metric.closedBall 0 (Real.sqrt (n : ℝ))
    B.Finite ∧ (B.ncard : ℝ) ≤ translateBound n R := by
  dsimp only
  let U := largestMinimizer R L
  let Q := quotLattice L (realSpan U)
  have : DiscreteTopology L := Commons.Lattice.Discrete.discreteTopology_of_le
    (n := n) (ℒ := ZVec n) (ℒ' := L) hL
  have : DiscreteTopology U := largestMinimizer_discrete hR hL
  have : DiscreteTopology Q := Commons.Lattice.Discrete.discreteTopology_quotLattice
    (ℒ' := U) (ℒ := L) (realSpan U) rfl (largestMinimizer_primitive hR hL)
  have hstab : ∀ M (_hM : M ≤ smulLattice R⁻¹ Q) [DiscreteTopology M], determinant M ≥ 1 :=
    fun M hM _ => scaledQuot_stable hR hL M hM
  have hrank : (Module.finrank ℤ Q : ℝ) ≤ (n : ℝ) := by exact_mod_cast lattice_rank_le Q
  have hn' : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  obtain ⟨hfin, hlog⟩ := scaledStable_translate_ball_log Q hR.le hstab c 0 1 (n : ℝ)
    (Real.sqrt (n : ℝ)) one_pos hn' hrank (by rw [one_mul])
  refine ⟨hfin, (le_max_right (1 : ℝ) _).trans ?_⟩
  have hexp := Real.exp_le_exp.mpr hlog
  rw [Real.exp_log (zero_lt_one.trans_le (le_max_left _ _))] at hexp
  exact hexp

/-- The scaled dual catalogue contains at most `dualBound n k₀ w R` vectors. -/
theorem dual_catalogue_finite_and_bound {n : ℕ} {R : ℝ} (hR : 1 < R)
    {L : Submodule ℤ (EuclideanSpace ℝ (Fin n))} (hL : L ≤ ZVec n) (k₀ : ℕ) (w : ℝ) :
    let A := dualScaled R L hR hL
    letI : DiscreteTopology A := dualScaled_discrete hR hL
    let F := shortSublatticeVectors A k₀ w (R * Real.sqrt (n : ℝ))
    F.Finite ∧ (F.ncard : ℝ) ≤ dualBound n k₀ w R := by
  dsimp only
  let A := dualScaled R L hR hL
  have : DiscreteTopology A := dualScaled_discrete hR hL
  have hstab : ∀ M (_hM : M ≤ A) [DiscreteTopology M], determinant M ≥ 1 :=
    fun M hM _ => dualScaled_stable hR hL M hM
  exact small_sublattice_vectors_ncard_le_of_short_vectors A (lattice_rank_le A) hstab
    (exists_catalogue_span_vectors A hstab)

theorem skel_idx_congr {n T R_cap : ℕ} {σ₁ σ₂ : MultiscaleSkeleton n T R_cap}
    (h : σ₁ = σ₂) (m : ℕ) (h₁ : m < σ₁.2.1.1.val) (h₂ : m < σ₂.2.1.1.val) :
    σ₁.2.1.2.1 ⟨m, h₁⟩ = σ₂.2.1.2.1 ⟨m, h₂⟩ := by
  subst h
  rfl

private theorem stage_indices {n T k₀ m : ℕ} [RowCode n] {hn : 2 ≤ n} {hk₀ : 1 ≤ k₀}
    {X : Matrix (Fin n) (Fin n) ℤ} {σ : MultiscaleSkeleton n T (rCap n T k₀)}
    (hσ : multiscaleSkeleton hn hk₀ X = σ) (hm : m ≤ T) :
    (multiscaleStages n k₀ X m).1 =
      List.ofFn (fun j : Fin (min (prefixCount σ (m + 1)) σ.2.1.1.val) =>
        σ.2.1.2.1 ⟨j.val, lt_of_lt_of_le j.isLt (Nat.min_le_right ..)⟩) := by
  have htake : (multiscaleStages n k₀ X m).1 =
      (multiscaleStages n k₀ X T).1.take (prefixCount σ (m + 1)) := by
    rw [← hσ, prefixCount_multiscaleSkeleton hn hk₀ X (by omega)]
    exact ((multiscaleStages_invariants hn hk₀ X T).2.2.2.2.2.2 m hm).1.symm
  have hlen : (multiscaleStages n k₀ X T).1.length = σ.2.1.1.val :=
    congrArg (fun τ => τ.2.1.1.val) hσ
  rw [htake]
  refine List.ext_getElem (by simp [hlen]) (fun j hj _ => ?_)
  have hmin : j < min (prefixCount σ (m + 1)) σ.2.1.1.val := by
    simpa only [List.length_take, hlen] using hj
  have hidx := lt_of_lt_of_le hmin (Nat.min_le_right _ _)
  rw [List.getElem_take, List.getElem_ofFn]
  exact skel_idx_congr hσ j (by rw [hσ]; exact hidx) hidx

private theorem stage_row_eq {n T k₀ m : ℕ} [RowCode n] {hn : 2 ≤ n} {hk₀ : 1 ≤ k₀}
    {X X₀ : Matrix (Fin n) (Fin n) ℤ} {σ : MultiscaleSkeleton n T (rCap n T k₀)}
    (hσ : multiscaleSkeleton hn hk₀ X₀ = σ) (hm : m ≤ T)
    (hp : projPrefix σ (m + 1) X = projPrefix σ (m + 1) X₀)
    {i : Fin n} (hi : i ∈ (multiscaleStages n k₀ X₀ m).1) :
    (fun j => X i j) = (fun j => X₀ i j) := by
  rw [stage_indices hσ hm] at hi
  obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hi
  let k : Fin σ.2.1.1.val := ⟨j.val, lt_of_lt_of_le j.isLt (Nat.min_le_right ..)⟩
  have hmem : ∃ a : Fin σ.2.1.1.val, a.val < prefixCount σ (m + 1) ∧
      σ.2.1.2.1 a = σ.2.1.2.1 k :=
    ⟨k, lt_of_lt_of_le j.isLt (Nat.min_le_left _ _), rfl⟩
  have h := congrFun hp (σ.2.1.2.1 k)
  simpa only [projPrefix, ite_eq_left hmem, Option.some.injEq] using h

/-- With the skeleton and prefix fixed, each row selected from the next prefix or
from the final matrix is determined by one entry in each of the two catalogues. -/
theorem stage_catalogue_ncard_le {n T k₀ m : ℕ} [RowCode n] {α ι : Type*} [Fintype ι]
    (hn : 2 ≤ n) (hk₀ : 1 ≤ k₀) (hm : m ≤ T)
    {G X₀ : Matrix (Fin n) (Fin n) ℤ} {σ : MultiscaleSkeleton n T (rCap n T k₀)}
    (hG₀ : X₀ * X₀ᵀ = G) (hσ₀ : multiscaleSkeleton hn hk₀ X₀ = σ)
    {piece : Set α} (hfin : piece.Finite)
    (X : piece → Matrix (Fin n) (Fin n) ℤ) (rows : ι → Fin n)
    (hX : ∀ x, RowsInCode (X x) ∧ X x * (X x)ᵀ = G ∧ multiscaleSkeleton hn hk₀ (X x) = σ)
    (hp : ∀ x, projPrefix σ (m + 1) (X x) = projPrefix σ (m + 1) X₀)
    (hinj : Function.Injective (fun x i => X x (rows i))) :
    (piece.ncard : ℝ) ≤
      (translateBound n (dyadicR m) * dualBound n k₀ (wThresh n m) (dyadicR m)) ^
        Fintype.card ι := by
  classical
  let R := dyadicR m
  have hR : 1 < R := dyadicR_gt_one m
  let w := wThresh n m
  let indices := (multiscaleStages n k₀ X₀ m).1
  let L := anchorLattice (indices.map (fun i j => X₀ i j))
  have hL : L ≤ ZVec n := L_W_le_ZVec _
  let U := largestMinimizer R L
  let Λ := quotLattice L (realSpan U)
  let A := dualScaled R L hR hL
  have : DiscreteTopology A := dualScaled_discrete hR hL
  let F := shortSublatticeVectors A k₀ w (R * Real.sqrt (n : ℝ))
  obtain ⟨hfinF, hcardF⟩ := dual_catalogue_finite_and_bound hR hL k₀ w
  let c i := (realSpan U)ᗮ.starProjection (rowVec (X₀ (rows i)))
  let B i := {y | y - c i ∈ Λ} ∩ Metric.closedBall 0 (Real.sqrt (n : ℝ))
  have hB (i : ι) : (B i).Finite ∧ ((B i).ncard : ℝ) ≤ translateBound n R :=
    translate_catalogue_finite_and_bound (by omega) hR hL (c i)
  have hmem (x : piece) (i : ι) :
      (realSpan U)ᗮ.starProjection (rowVec (X x (rows i))) ∈ B i ∧
        R • (realSpan U).starProjection (rowVec (X x (rows i))) ∈ F := by
    obtain ⟨hcode, hG, hσ⟩ := hX x
    have hindex : (multiscaleStages n k₀ (X x) m).1 = indices :=
      (stage_indices hσ hm).trans (stage_indices hσ₀ hm).symm
    have hrow (j : Fin n) (hj : j ∈ indices) : (fun k => X x j k) = (fun k => X₀ j k) :=
      stage_row_eq hσ₀ hm (hp x) hj
    have hrows : (multiscaleStages n k₀ (X x) m).1.map (fun i j => X x i j) =
        indices.map (fun i j => X₀ i j) := by
      rw [hindex]
      exact List.map_congr_left hrow
    have hnrm := RowCode.norm_le _ (hcode (rows i))
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · exact gram_projection_sub_mem hG hG₀ (indices.map (fun i j => X₀ i j)) (by
        intro row hmem
        obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hmem
        exact ⟨j, hrow j hj, rfl⟩) (realSpan U) (rows i)
    · rw [Metric.mem_closedBall, dist_zero_right]
      exact Real.le_sqrt_of_sq_le ((proj_norm_sq_le (realSpan U)ᗮ _).trans hnrm)
    · have hstop := stageStep_none_spec hR (X x) (multiscaleStages n k₀ (X x) m).1
        (multiscaleStages_invariants hn hk₀ (X x) m).2.2.2.2.2.1 (rows i)
      have hstopL : rankDrop R L (X x (rows i)) < k₀ ∧
          potentialRise R L (X x (rows i)) hR hL ≤ w := by simpa [L, indices, hrows] using hstop
      exact scaledProjection_mem_catalogue hR hL _ (Real.le_sqrt_of_sq_le hnrm)
        hstopL.1 hstopL.2
  let : Fintype piece := hfin.fintype
  let : ∀ i, Fintype (B i) := fun i => (hB i).1.fintype
  let : Fintype F := hfinF.fintype
  let encode : piece → (∀ i, B i × F) := fun x i => ⟨⟨_, (hmem x i).1⟩, ⟨_, (hmem x i).2⟩⟩
  have hencode : Function.Injective encode := by
    intro x y hxy
    apply hinj
    funext i
    exact rowVec_injective (eq_of_scaled_projections (realSpan U) (zero_lt_one.trans hR).ne'
      (congrArg (fun f => ((f i).1 : EuclideanSpace ℝ (Fin n))) hxy)
      (congrArg (fun f => ((f i).2 : EuclideanSpace ℝ (Fin n))) hxy))
  have hcard : piece.ncard ≤ ∏ i, (B i).ncard * F.ncard := by
    calc
      piece.ncard = Fintype.card piece := by rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
      _ ≤ Fintype.card (∀ i, B i × F) := Fintype.card_le_of_injective encode hencode
      _ = ∏ i, (B i).ncard * F.ncard := by
        rw [Fintype.card_pi]
        refine Finset.prod_congr rfl (fun i _ => ?_)
        rw [Fintype.card_prod, ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
          Nat.card_coe_set_eq, Nat.card_coe_set_eq]
  calc
    (piece.ncard : ℝ) ≤ ∏ i, ((B i).ncard : ℝ) * F.ncard := by exact_mod_cast hcard
    _ ≤ ∏ _i : ι, translateBound n R * dualBound n k₀ w R := by
      refine Finset.prod_le_prod₀ (fun _ _ => by positivity) (fun i _ => ?_)
      exact mul_le_mul (hB i).2 hcardF (Nat.cast_nonneg _) (by unfold translateBound; positivity)
    _ = _ := by rw [Finset.prod_const, Finset.card_univ]

/-- For a fixed skeleton `σ`, the realizations of `G` with rows in the row code give
finite prefix sets after stages `j` and `j + 1`. The total number of prefixes after
stage `j + 1` is at most the number after stage `j` times
`(translateBound · dualBound)^{detCount σ j}`. -/
theorem stage_transition_ncard_le {n T k₀ : ℕ} [RowCode n] (hn : 2 ≤ n)
    (hk₀ : 1 ≤ k₀)
    (G : Matrix (Fin n) (Fin n) ℤ) (σ : MultiscaleSkeleton n T (rCap n T k₀))
    (j : Fin T) :
    let sameCode : Set (Matrix (Fin n) (Fin n) ℤ) :=
      {X | RowsInCode X ∧ X * Xᵀ = G ∧ multiscaleSkeleton hn hk₀ X = σ}
    let F_prev := projPrefix σ (j.val + 1) '' sameCode
    let F_next := projPrefix σ (j.val + 2) '' sameCode
    F_prev.Finite ∧ F_next.Finite ∧
    (F_next.ncard : ℝ) ≤ (F_prev.ncard : ℝ) *
      (translateBound n (dyadicR j.val) * dualBound n k₀ (wThresh n j.val) (dyadicR j.val)) ^
        (detCount σ j) := by
  classical
  dsimp only
  let sameCode : Set (Matrix (Fin n) (Fin n) ℤ) :=
    {X | RowsInCode X ∧ X * Xᵀ = G ∧ multiscaleSkeleton hn hk₀ X = σ}
  let F_prev := projPrefix σ (j.val + 1) '' sameCode
  let F_next := projPrefix σ (j.val + 2) '' sameCode
  have hfin_fib : sameCode.Finite :=
    (finite_codeRealizations n G).subset (fun X hX => ⟨hX.1, hX.2.1⟩)
  have hfin_prev : F_prev.Finite := hfin_fib.image _
  have hfin_next : F_next.Finite := hfin_fib.image _
  refine ⟨hfin_prev, hfin_next, ?_⟩
  let B_step : ℝ := translateBound n (dyadicR j.val) *
    dualBound n k₀ (wThresh n j.val) (dyadicR j.val)
  let piece : F_prev → Set (Fin n → Option (Fin n → ℤ)) := fun p =>
    {q ∈ F_next | ∃ X ∈ sameCode, projPrefix σ (j.val + 1) X = p.1 ∧
      projPrefix σ (j.val + 2) X = q}
  have hpiece_bound : ∀ p : F_prev,
      (piece p).Finite ∧ ((piece p).ncard : ℝ) ≤ B_step ^ (detCount σ j) := by
    intro p
    have hfin_p : (piece p).Finite := hfin_next.subset (fun q hq => hq.1)
    refine ⟨hfin_p, ?_⟩
    rcases p.2 with ⟨X₀, hX₀, hp_eq⟩
    let X (q : piece p) := Classical.choose q.2.2
    let row (k : detPositions σ j) := σ.2.1.2.1 k.1
    have hinj : Function.Injective (fun q k => X q (row k)) := by
      intro q₁ q₂ hEq
      apply Subtype.ext
      let X₁ := Classical.choose q₁.2.2
      let X₂ := Classical.choose q₂.2.2
      have hX₁_spec := Classical.choose_spec q₁.2.2
      have hX₂_spec := Classical.choose_spec q₂.2.2
      rw [← hX₁_spec.2.2, ← hX₂_spec.2.2]
      funext i
      by_cases hi_rec2 : ∃ k : Fin σ.2.1.1.val, k.val < prefixCount σ (j.val + 2) ∧
        σ.2.1.2.1 k = i
      · rcases hi_rec2 with ⟨k, hk_lt, rfl⟩
        have hsome : projPrefix σ (j.val + 2) X₁ (σ.2.1.2.1 k) = some (fun col =>
          X₁ (σ.2.1.2.1 k) col) := by
          unfold projPrefix
          rw [ite_eq_left ⟨k, hk_lt, rfl⟩]
        have hsome2 : projPrefix σ (j.val + 2) X₂ (σ.2.1.2.1 k) = some (fun col =>
          X₂ (σ.2.1.2.1 k) col) := by
          unfold projPrefix
          rw [ite_eq_left ⟨k, hk_lt, rfl⟩]
        rw [hsome, hsome2]
        congr 1
        by_cases hk_prev : k.val < prefixCount σ (j.val + 1)
        · have hp1 : projPrefix σ (j.val + 1) X₁ (σ.2.1.2.1 k) =
              projPrefix σ (j.val + 1) X₂ (σ.2.1.2.1 k) := by
            rw [hX₁_spec.2.1, hX₂_spec.2.1]
          unfold projPrefix at hp1
          rw [ite_eq_left ⟨k, hk_prev, rfl⟩, ite_eq_left ⟨k, hk_prev, rfl⟩] at hp1
          exact Option.some.inj hp1
        · by_cases hrank_b : σ.2.1.2.2 k = true
          · rcases stage_anchor_row_det hn hk₀ hX₁_spec.1.1 hX₁_spec.1.2.2 k
              (Or.inr hrank_b) with
              ⟨r₁, hr₁_idx, hr₁⟩
            rcases stage_anchor_row_det hn hk₀ hX₂_spec.1.1 hX₂_spec.1.2.2 k
              (Or.inr hrank_b) with
              ⟨r₂, hr₂_idx, hr₂⟩
            have hr_eq : r₁ = r₂ := Fin.ext (hr₁_idx.trans hr₂_idx.symm)
            rw [← hr₁, ← hr₂, hr_eq]
          · have hk_false : σ.2.1.2.2 k = false := Bool.eq_false_iff.mpr hrank_b
            have hk_det : k ∈ detPositions σ j := Finset.mem_filter.mpr
              ⟨Finset.mem_univ _, by omega, hk_lt, hk_false⟩
            have hEq_k := congrFun hEq ⟨k, hk_det⟩
            exact hEq_k
      · have hnone1 : projPrefix σ (j.val + 2) X₁ i = none := by
          unfold projPrefix
          rw [ite_eq_right hi_rec2]
        have hnone2 : projPrefix σ (j.val + 2) X₂ i = none := by
          unfold projPrefix
          rw [ite_eq_right hi_rec2]
        rw [hnone1, hnone2]
    have hb := stage_catalogue_ncard_le hn hk₀ (Nat.le_of_lt j.isLt) hX₀.2.1 hX₀.2.2
      hfin_p X row (fun q => (Classical.choose_spec q.2.2).1)
      (fun q => (Classical.choose_spec q.2.2).2.1.trans hp_eq.symm) hinj
    simpa only [Fintype.card_coe, B_step, detCount] using hb
  have hcover_next : F_next ⊆ ⋃ p : F_prev, piece p := by
    intro q hq
    rcases hq with ⟨X, hX, rfl⟩
    refine Set.mem_iUnion.mpr ⟨⟨projPrefix σ (j.val + 1) X, ⟨X, hX, rfl⟩⟩, ?_⟩
    exact ⟨⟨X, hX, rfl⟩, X, hX, rfl, rfl⟩
  let : Fintype F_prev := hfin_prev.fintype
  simpa only [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq] using
    ncard_le_of_bounded_cover piece hcover_next hpiece_bound

end MultiscalePrefixes

end HadamardCount.Multiscale
