/-
Copyright (c) 2026 Benedek Blackthorn. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HadamardCount.Listing.Machine.Contracts
import HadamardCount.Listing.Machine.Proof.EliminationSetup
import HadamardCount.Listing.Machine.Input
import HadamardCount.Listing.Meter.WordFit

/-!
# Pivot selection table fill and step lemmas

This module proves the cell-fill loop, Gram table copy, pivot gate and table swap
used by pivot selection.
-/

public section

namespace HadamardCount.Listing.Machine

open Code Code.Reg
open Listing.Elimination (Word Grid Schur)

theorem firstSetupLength : (Code.FirstSetup.code 0 0).length = 41 := rfl

local macro "selection_fit" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| (simp (disch := (first | assumption | decide)) only [inRange_cons, inRange_nil,
    Config.write, Operand.ints_memory, Operand.ints_const, Operand.ints_input,
    Operand.val_memory, Operand.val_const, Operand.val_input,
    Function.update_self, Function.update_of_ne, List.cons_append, List.nil_append,
    List.singleton_append, and_true, true_and, Nat.cast_ofNat, Address.ints_two, Address.val_two,
    add_zero, zero_add, firstSetupLength, Code.Elimination.rejected, Code.Elimination.nextSelection,
    Code.Elimination.startSelection, Code.Elimination.checkRank, Code.Elimination.selectRow,
    Nat.reduceAdd, $ts,*] <;> omega))

local macro "selection_cond" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| simp (disch := (first | assumption | decide)) [Comparison.holds, Config.write,
    Function.update_of_ne, $ts,*])

theorem signedBounds {a : ℤ} {b : ℕ} (h : a.natAbs ≤ b) :
    -(b : ℤ) ≤ a ∧ a ≤ b := by omega

theorem cap_le_scratch (b : ℕ) : 2 ^ b ≤ 2 * (2 ^ b) ^ 2 := by
  have h : 1 ≤ 2 ^ b := Nat.one_le_pow _ _ (by decide)
  nlinarith


namespace SelectionProof


private theorem addressCap (x : Instance) : max (candidateStart x.t x.n) 512 ≤ 2 ^ x.bc := by
  let s := x.t + x.n + 2
  have hs : 2 ≤ s := by dsimp [s]; omega
  have ht : x.t ≤ s := by dsimp [s]; omega
  have hn : x.n ≤ s := by dsimp [s]; omega
  have ht2 := Nat.mul_le_mul ht ht
  have hn2 := Nat.mul_le_mul hn hn
  have hss : 4 ≤ s * s := Nat.mul_le_mul hs hs
  have hsmall : candidateStart x.t x.n ≤ 128 * s ^ 2 := by
    unfold candidateStart eliminationStart
    have hts : 2 * s ≤ s * s := Nat.mul_le_mul_right s hs
    nlinarith
  have hsPow : s ≤ 2 ^ s := Nat.le_of_lt (Nat.lt_two_pow_self)
  have hpow : 128 * s ^ 2 ≤ 2 ^ (2 * s + 7) := by
    rw [pow_add, mul_comm 2 s, pow_mul]
    exact Nat.mul_le_mul (by decide : 128 ≤ 2 ^ 7) (Nat.pow_le_pow_left hsPow 2) |>.trans_eq
      (Nat.mul_comm _ _)
  have hbc : 2 * s + 7 ≤ x.bc := by
    change 2 * s + 7 ≤ 4 * s * (x.b + x.t + 2) + 4
    have : 4 * s * 2 ≤ 4 * s * (x.b + x.t + 2) := Nat.mul_le_mul_left _ (by omega)
    omega
  exact (max_le hsmall (by rw [pow_two]; omega)).trans
    (hpow.trans (Nat.pow_le_pow_right (by decide) hbc))

private theorem addressFits (x : Instance) :
    max (candidateStart x.t x.n) 512 ≤ eliminationScratchBound x :=
  (addressCap x).trans (coefficientCap_le_eliminationScratchBound x)

theorem gramWord (x : Instance) (i j : Fin x.t) : (x.G i j).natAbs ≤ 2 ^ x.bc := by
  have h : 2 + maxEntry x.G ≤ 2 ^ x.b := Nat.le_pow_clog (by decide) _
  have hb : x.b ≤ x.bc := by
    change x.b ≤ 4 * (x.t + x.n + 2) * (x.b + x.t + 2) + 4
    have hmul : 1 * (x.b + x.t + 2) ≤ 4 * (x.t + x.n + 2) * (x.b + x.t + 2) :=
      Nat.mul_le_mul_right _ (by omega)
    omega
  exact (Instructions.entry_le x.G i j).trans ((by omega : maxEntry x.G ≤ 2 ^ x.b).trans
    (Nat.pow_le_pow_right (by decide) hb))

theorem readWord {m b : ℕ} (A : Grid m b) (i j : ℕ)
    (hi : i < A.rows) (hj : j < A.cols) :
    EliminationOption.read A i j = some (A.words.get ⟨i * A.cols + j, rowIndex_lt hi hj⟩) := by
  simp [EliminationOption.read, hi, hj, rowIndex_lt hi hj]

theorem gridShape {m b r s : ℕ} {f : ℕ → ℕ → Option (Word b)} {A : Grid m b}
    (h : EliminationOption.grid r s f = some A) : A.rows = r ∧ A.cols = s := by
  unfold EliminationOption.grid at h
  split at h
  · rename_i hbound
    cases hwords : Vector.ofFnM (n := r * s) (fun i => f (i.val / s) (i.val % s)) with
    | none => simp [hwords] at h
    | some words =>
      simp [hwords] at h
      subst A
      exact ⟨rfl, rfl⟩
  · simp at h

/-- Register addresses writable during pivot selection and Schur updates. -/
@[expose]
def selectionRegisters : Finset ℕ :=
  {workX, workY, pivotIndex, tableIndex, tableRow, tableColumn, workZ, readTable, writeTable,
    previousPivot, rank, tableOffset, pivot, workA, workC, quotientValue, remainder}

/-- All memory cells writable during pivot selection and Schur updates. -/
@[expose]
def selectionCells (x : Instance) : Finset ℕ :=
  selectionRegisters ∪ (Phase.elimination.arrays x.t x.n)

private theorem selectionCells_subset (x : Instance) :
    selectionCells x ⊆ Phase.elimination.cells x.t x.n := by
  apply Finset.union_subset_union_left
  decide

theorem firstTable_address (x : Instance) {k : ℕ} (hk : k < 2 * x.t * x.t) :
    firstTableStart x + k ∈ Phase.elimination.arrays x.t x.n := by
  rw [Nat.mul_assoc] at hk
  simp only [Phase.arrays, Finset.mem_Ico, firstTableStart, candidateStart, Nat.mul_assoc]
  omega

theorem secondTable_address (x : Instance) {k : ℕ} (hk : k < 2 * x.t * x.t) :
    secondTableStart x + k ∈ Phase.elimination.arrays x.t x.n := by
  rw [Nat.mul_assoc] at hk
  simp only [Phase.arrays, Finset.mem_Ico, firstTableStart, secondTableStart, candidateStart,
    Nat.mul_assoc]
  omega

private theorem pivotRow_address (x : Instance) {k : ℕ} (hk : k < x.t) :
    eliminationStart x.n + k ∈ Phase.elimination.arrays x.t x.n := by
  simp only [Phase.arrays, Finset.mem_Ico, candidateStart]
  omega

theorem bases_values {x : Instance} {c : Config}
    (h : EliminationState x c) (ht : TableBases c) :
    (c.mem readTable = (firstTableStart x : ℕ) ∧ c.mem writeTable = (secondTableStart x : ℕ)) ∨
    (c.mem readTable = (secondTableStart x : ℕ) ∧ c.mem writeTable = (firstTableStart x : ℕ)) := by
  obtain ⟨_, _, _, _, _, _, _, hf, hs, _⟩ := h
  obtain ⟨hr, hw⟩ | ⟨hr, hw⟩ := ht
  · left
    rw [hr, hw, hf, hs]
    push_cast
    exact ⟨rfl, rfl⟩
  · right
    rw [hr, hw, hf, hs]
    push_cast
    exact ⟨rfl, rfl⟩

theorem grid_address {x : Instance} {c : Config} {A : Grid x.t x.bc}
    (h : EliminationState x c) (ha : HoldsGrid x A c) (k : Fin (A.rows * A.cols)) :
    (c.mem readTable).toNat + k.val ∈ Phase.elimination.arrays x.t x.n := by
  have hcell := A.cells
  rw [A.words.size_toArray] at hcell
  have hk := k.isLt.trans_le hcell
  obtain ⟨hr, _⟩ | ⟨hr, _⟩ := bases_values h ha.1
  · exact (show (c.mem readTable).toNat = firstTableStart x by rw [hr, Int.toNat_natCast]) ▸
      firstTable_address x hk
  · exact (show (c.mem readTable).toNat = secondTableStart x by rw [hr, Int.toNat_natCast]) ▸
      secondTable_address x hk

theorem tables_disjoint {x : Instance} {c : Config}
    (h : EliminationState x c) (ht : TableBases c) {i j : ℕ}
    (hi : i < 2 * x.t * x.t) (hj : j < 2 * x.t * x.t) :
    (c.mem readTable).toNat + i ≠ (c.mem writeTable).toNat + j := by
  obtain ⟨hr, hw⟩ | ⟨hr, hw⟩ := bases_values h ht <;>
    simp only [hr, hw, Int.toNat_natCast, secondTableStart] <;> omega

/-- Weakest-precondition execution predicate for pivot selection and Schur updates. -/
abbrev selWp (x : Instance) (c : Config) (post : ℕ → Config → Prop) :=
  Wp listingProgram x.input (eliminationScratchBound x) (selectionCells x) c post

theorem writeReg (x : Instance) {a : ℕ} (ha : a ∈ selectionRegisters) :
    a ∈ selectionCells x := Finset.mem_union_left _ ha

private theorem writeArray (x : Instance) {a : ℕ} (ha : a ∈ Phase.elimination.arrays x.t x.n) :
    a ∈ selectionCells x := Finset.mem_union_right _ ha

theorem keeps_eliminationState {x : Instance} {c c' : Config}
    (h : Agrees (selectionCells x) (eliminationScratchBound x) c c') (hs : EliminationState x c) :
    EliminationState x c' := by
  have keep (a : ℕ) (ha : a ≤ 70) (h₁ : a ≠ workX) (h₂ : a ≠ workY) (h₃ : a ≠ pivotIndex) :
      c'.mem a = c.mem a := by
    rcases h a with hs | ⟨hh, _⟩
    · exact hs.1
    · simp only [selectionCells, selectionRegisters, Phase.arrays, Finset.mem_union,
        Finset.mem_insert, Finset.mem_singleton, Finset.mem_Ico] at hh
      simp only [workX, workY, pivotIndex, tableIndex, tableRow, tableColumn, workZ,
        readTable, writeTable, previousPivot, rank, tableOffset, pivot, workA, workC,
        quotientValue, remainder, eliminationStart] at hh
      change a ≠ 56 at h₁
      change a ≠ 58 at h₂
      change a ≠ 61 at h₃
      omega
  unfold EliminationState FirstSetupState at *
  simpa only [keep maximumEntry (by decide) (by decide) (by decide) (by decide),
    keep maxDiagonal (by decide) (by decide) (by decide) (by decide),
    keep Reg.nonnegative (by decide) (by decide) (by decide) (by decide),
    keep entryLimit (by decide) (by decide) (by decide) (by decide),
    keep gramBitCount (by decide) (by decide) (by decide) (by decide),
    keep coefficientBits (by decide) (by decide) (by decide) (by decide),
    keep positiveCap (by decide) (by decide) (by decide) (by decide),
    keep negativeCap (by decide) (by decide) (by decide) (by decide),
    keep gramCells (by decide) (by decide) (by decide) (by decide),
    keep pivotRowsBase (by decide) (by decide) (by decide) (by decide),
    keep firstTableBase (by decide) (by decide) (by decide) (by decide),
    keep secondTableBase (by decide) (by decide) (by decide) (by decide),
    keep termsBase (by decide) (by decide) (by decide) (by decide),
    keep coefficientsBase (by decide) (by decide) (by decide) (by decide),
    keep candidateBase (by decide) (by decide) (by decide) (by decide),
    keep fullStackBase (by decide) (by decide) (by decide) (by decide)] using hs

theorem labelFits (x : Instance) : 512 ≤ eliminationScratchBound x :=
  (le_max_right _ _).trans (addressFits x)

private theorem candidateFits (x : Instance) : candidateStart x.t x.n ≤ eliminationScratchBound x :=
  (le_max_left _ _).trans (addressFits x)

private theorem dimensionFits (x : Instance) :
    x.t ≤ eliminationScratchBound x ∧ x.n ≤ eliminationScratchBound x := by
  have h := candidateFits x
  simp only [candidateStart, eliminationStart, Nat.mul_assoc] at h
  have hn : x.n ≤ x.n * x.n := by
    by_cases nz : x.n = 0
    · simp [nz]
    · simpa using Nat.mul_le_mul_left x.n (show 1 ≤ x.n by omega)
  omega

theorem rejectionJump {x : Instance} {c : Config}
    (hpc : c.pc = Code.Elimination.rejected eliminationAt) :
    selWp x c (fun steps c' =>
      steps = 1 ∧ c'.pc = fullSetupAt ∧ c'.mem = c.mem ∧
        c'.records = c.records ∧ c'.current = c.current) := by
  have h := labelFits x
  refine Wp.jump (by rw [hpc]; exact elimination_placed.fetch eliminationBlock_rejected) ?_ ?_
  · rw [fullSetupAt_eq]
    omega
  · exact Wp.done ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem selectionGate {x : Instance} {c : Config} (p : Word x.bc)
    (k : Fin x.t) (r : ℕ) (hpc : c.pc = eliminationAt + 52)
    (hp : c.mem pivot = p.val) (hk : c.mem pivotIndex = k.val)
    (hr : c.mem rank = r) (hbase : c.mem pivotRowsBase = eliminationStart x.n)
    (hrt : r ≤ x.t) (hrn : r ≤ x.n) :
    selWp x c fun steps c' =>
      steps ≤ 7 ∧ c'.current = c.current ∧ c'.records = c.records ∧
      if p.val < 0 then c'.pc = Code.Elimination.rejected eliminationAt ∧ c'.mem = c.mem
      else if p.val = 0 then c'.pc = Code.Elimination.nextSelection eliminationAt ∧ c'.mem = c.mem
      else if r < x.n ∧ r < x.t then
        c'.pc = Code.Elimination.updateSchurCell eliminationAt ∧
          c'.mem = Function.update (Function.update (Function.update c.mem
            (eliminationStart x.n + r) k.val) rank (r + 1 : ℕ)) tableIndex 0
      else c'.pc = Code.Elimination.rejected eliminationAt ∧ c'.mem = c.mem := by
  have hv := labelFits x
  obtain ⟨ht, hn⟩ := dimensionFits x
  have bp := signedBounds (p.property.trans (coefficientCap_le_eliminationScratchBound x))
  have hi := k.isLt
  have headT : x.input 0 = x.t := rfl
  have headN : x.input 1 = x.n := rfl
  have hneg : (Code.Elimination.rejected eliminationAt : ℤ) ≤ eliminationScratchBound x := by
    change (260 : ℤ) ≤ eliminationScratchBound x
    omega
  have hzero : (Code.Elimination.nextSelection eliminationAt : ℤ) ≤ eliminationScratchBound x := by
    change (127 : ℤ) ≤ eliminationScratchBound x
    omega
  by_cases neg : p.val < 0
  · refine Wp.jumpIf_pos (by rw [hpc]; exact elimination_placed.fetch (i := 52) rfl) ?_ ?_ ?_
    · selection_cond [hp, neg]
    · selection_fit [hp]
    exact Wp.done (by simp [neg])
  refine Wp.jumpIf_neg (by rw [hpc]; exact elimination_placed.fetch (i := 52) rfl) ?_ ?_ ?_
  · selection_cond [hp, neg]
  · selection_fit [hp]
  by_cases zero : p.val = 0
  · refine Wp.jumpIf_pos (by rw [hpc]; exact elimination_placed.fetch (i := 53) rfl) ?_ ?_ ?_
    · selection_cond [hp, zero]
    · selection_fit [hp]
    exact Wp.done (by simp [zero])
  refine Wp.jumpIf_neg (by rw [hpc]; exact elimination_placed.fetch (i := 53) rfl) ?_ ?_ ?_
  · selection_cond [hp, zero]
  · selection_fit [hp]
  by_cases hnlt : r < x.n
  · refine Wp.jumpIf_neg (by rw [hpc]; exact elimination_placed.fetch (i := 54) rfl) ?_ ?_ ?_
    · selection_cond [hr, headN, hnlt]
    · selection_fit [hr, headN]
    by_cases htlt : r < x.t
    · refine Wp.jumpIf_neg (by rw [hpc]; exact elimination_placed.fetch (i := 55) rfl) ?_ ?_ ?_
      · selection_cond [hr, headT, htlt]
      · selection_fit [hr, headT]
      have ha := pivotRow_address x htlt
      have hcand := candidateFits x
      have haddr := (Finset.mem_Ico.mp ha).2
      have harr : (offsets 0 pivotRowsBase rank).val c.mem = (eliminationStart x.n + r : ℕ) := by
        simp [hbase, hr]
      refine Wp.store (by rw [hpc]; exact elimination_placed.fetch (i := 56) rfl) harr
        ?_ (writeArray _ ha) ?_
      · selection_fit [hbase, hr, hk]
      have hrDiff : rank ≠ eliminationStart x.n + r := by
        change 78 ≠ 132 + 4 * x.n * x.n + r
        omega
      refine Wp.compute (by rw [hpc]; exact elimination_placed.fetch (i := 57) rfl)
        (v := (r + 1 : ℕ)) ?_ ?_ (writeReg _ (by decide)) ?_
      · simp [ArithOp.apply, Config.write, hr, Function.update_of_ne hrDiff]
      · selection_fit [hr, Function.update_of_ne hrDiff]
      refine Wp.assign (by rw [hpc]; exact elimination_placed.fetch (i := 58) rfl)
        ?_ (writeReg _ (by decide)) ?_
      · selection_fit []
      exact Wp.done (by simp [neg, zero, hnlt, htlt, hk, hpc, Config.write])
    · refine Wp.jumpIf_pos (by rw [hpc]; exact elimination_placed.fetch (i := 55) rfl) ?_ ?_ ?_
      · selection_cond [hr, headT, Nat.le_of_not_gt htlt]
      · selection_fit [hr, headT]
      exact Wp.done (by simp [neg, zero, hnlt, htlt])
  · refine Wp.jumpIf_pos (by rw [hpc]; exact elimination_placed.fetch (i := 54) rfl) ?_ ?_ ?_
    · selection_cond [hr, headN, Nat.le_of_not_gt hnlt]
    · selection_fit [hr, headN]
    exact Wp.done (by simp [neg, zero, hnlt])

theorem cellIndices {t : ℕ} (k : Fin (t * t)) :
    k.val / t < t ∧ k.val % t < t ∧ k.val / t * t + k.val % t = k.val := by
  have ht : 0 < t := by
    by_contra! h
    exact Fin.elim0 (Fin.cast (by rw [Nat.eq_zero_of_le_zero h]) k)
  exact ⟨(Nat.div_lt_iff_lt_mul ht).mpr k.isLt, Nat.mod_lt _ ht,
    by simpa [Nat.mul_comm, Nat.add_comm] using Nat.mod_add_div k.val t⟩

/-- The `k`-th row-major entry of `x.G` packaged as a bounded elimination word. -/
@[expose]
def gramCell (x : Instance) (k : Fin (x.t * x.t)) : Word x.bc :=
  let i : Fin x.t := ⟨k.val / x.t, (cellIndices k).1⟩
  let j : Fin x.t := ⟨k.val % x.t, (cellIndices k).2.1⟩
  ⟨x.G i j, gramWord x i j⟩

/-- The `x.t × x.t` input Gram matrix packaged as an initial elimination grid. -/
@[expose]
def gramGrid (x : Instance) : Grid x.t x.bc :=
  ⟨x.t, x.t, le_rfl, by omega, Vector.ofFn (gramCell x)⟩

theorem gramGrid_eq (x : Instance) :
    EliminationOption.grid x.t x.t (EliminationOption.inputWord x.bc x.G) = some (gramGrid x) := by
  have hh : x.t ≤ x.t ∧ x.t ≤ 2 * x.t := ⟨le_rfl, by omega⟩
  unfold EliminationOption.grid
  rw [dite_eq_left hh]
  have hv := (EliminationOption.ofFnM_some_iff
    (fun k : Fin (x.t * x.t) => EliminationOption.inputWord x.bc x.G
      (k.val / x.t) (k.val % x.t)) (Vector.ofFn (gramCell x))).mpr (fun k => by
    obtain ⟨hi, hj, _⟩ := cellIndices k
    change EliminationOption.inputWord x.bc x.G _ _ = some (Vector.ofFn (gramCell x))[k.val]
    rw [Vector.getElem_ofFn]
    unfold EliminationOption.inputWord
    rw [dite_eq_left hi, dite_eq_left hj]
    simp [EliminationOption.word, gramCell, gramWord])
  simp only [hv, bind, Option.bind_some]
  rfl

theorem tableSwap {x : Instance} {c : Config} {A : Grid x.t x.bc} (p : Word x.bc)
    (hpc : c.pc = eliminationAt + 82) (hs : EliminationState x c) (ht : TableBases c)
    (hp : c.mem pivot = p.val)
    (hA : ∀ k : Fin (A.rows * A.cols),
      c.mem ((c.mem writeTable).toNat + k.val) = (A.words.get k).val) :
    selWp x c fun steps c' =>
      steps = 4 ∧ c'.pc = Code.Elimination.nextSelection eliminationAt ∧
      HoldsGrid x A c' ∧ c'.mem previousPivot = p.val ∧
      c'.current = c.current ∧ c'.records = c.records ∧
      ∀ j, j ≠ workX → j ≠ readTable → j ≠ writeTable → j ≠ previousPivot →
        c'.mem j = c.mem j := by
  obtain ⟨br, bw⟩ : 0 ≤ c.mem readTable ∧ c.mem readTable ≤ eliminationScratchBound x :=
    have h := candidateFits x
    have hfirst : firstTableStart x ≤ candidateStart x.t x.n := by
      simp only [firstTableStart, candidateStart]
      omega
    have hsecond : secondTableStart x ≤ candidateStart x.t x.n := by
      simp only [firstTableStart, secondTableStart, candidateStart, Nat.mul_assoc]
      omega
    (bases_values hs ht).elim
      (fun hh => by rw [hh.1]; exact ⟨by positivity, by exact_mod_cast hfirst.trans h⟩)
      (fun hh => by rw [hh.1]; exact ⟨by positivity, by exact_mod_cast hsecond.trans h⟩)
  obtain ⟨cr, cw⟩ : 0 ≤ c.mem writeTable ∧ c.mem writeTable ≤ eliminationScratchBound x :=
    have h := candidateFits x
    have hfirst : firstTableStart x ≤ candidateStart x.t x.n := by
      simp only [firstTableStart, candidateStart]
      omega
    have hsecond : secondTableStart x ≤ candidateStart x.t x.n := by
      simp only [firstTableStart, secondTableStart, candidateStart, Nat.mul_assoc]
      omega
    (bases_values hs ht).elim
      (fun hh => by rw [hh.2]; exact ⟨by positivity, by exact_mod_cast hsecond.trans h⟩)
      (fun hh => by rw [hh.2]; exact ⟨by positivity, by exact_mod_cast hfirst.trans h⟩)
  have hlabel := labelFits x
  have hword := signedBounds (p.property.trans (coefficientCap_le_eliminationScratchBound x))
  refine Wp.assign (by rw [hpc]; exact elimination_placed.fetch (i := 82) rfl) ?_
    (writeReg _ (by decide)) ?_
  · selection_fit []
  refine Wp.assign (by rw [hpc]; exact elimination_placed.fetch (i := 83) rfl) ?_
    (writeReg _ (by decide)) ?_
  · selection_fit []
  refine Wp.assign (by rw [hpc]; exact elimination_placed.fetch (i := 84) rfl) ?_
    (writeReg _ (by decide)) ?_
  · selection_fit []
  refine Wp.assign (by rw [hpc]; exact elimination_placed.fetch (i := 85) rfl) ?_
    (writeReg _ (by decide)) ?_
  · selection_fit [hp]
  apply Wp.done
  refine ⟨rfl, by rw [hpc], ⟨?_, ?_⟩, ?_, rfl, rfl, ?_⟩
  · unfold TableBases at *
    simp (disch := decide) only [Config.write, Operand.val_memory, Function.update_self,
      Function.update_of_ne]
    exact ht.elim (fun h => Or.inr h.symm) (fun h => Or.inl h.symm)
  · intro i
    have hcells := A.cells
    rw [A.words.size_toArray] at hcells
    have hik := i.isLt.trans_le hcells
    have haddr : eliminationStart x.n ≤ (c.mem writeTable).toNat + i.val := by
      obtain ⟨_, h⟩ | ⟨_, h⟩ := bases_values hs ht
      · simpa only [h, Int.toNat_natCast] using (Finset.mem_Ico.mp (secondTable_address x hik)).1
      · simpa only [h, Int.toNat_natCast] using (Finset.mem_Ico.mp (firstTable_address x hik)).1
    have hdj (r : ℕ) (hr : r < 132) : (c.mem writeTable).toNat + i.val ≠ r := by
      unfold eliminationStart at haddr
      omega
    simpa (disch := (first | decide | (apply hdj; decide))) only [Config.write,
      Operand.val_memory, Function.update_self, Function.update_of_ne] using hA i
  · selection_cond [hp]
  · intro j hj₁ hj₂ hj₃ hj₄
    simp (disch := (first | assumption | decide)) [Config.write, Function.update_of_ne]

private theorem bitWidth (x : Instance) : bits (eliminationScratchBound x : ℕ) = 2 * x.bc + 3 := by
  change (Int.natAbs (↑(2 ^ (2 * x.bc + 2) : ℕ))).size = _
  rw [Int.natAbs_natCast, Nat.size_pow]

private theorem width_le_meter (x : Instance) :
    bits (eliminationScratchBound x : ℕ) ≤ Listing.Elimination.wordBits x.t x.n x.b := by
  rw [bitWidth]
  unfold Listing.Elimination.wordBits Instance.bc
  omega

theorem selectionTime (x : Instance) {steps : ℕ} (h : steps ≤ 80 * (x.t + 1) ^ 3) :
    steps * (bits (eliminationScratchBound x : ℕ) + 1) ^ 2 ≤ eliminationCost x := by
  let s := x.t + x.n + x.b + 2
  have hs : 2 ≤ s := by dsimp [s]; omega
  have hstep : steps ≤ 80 * s ^ 3 :=
    h.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by dsimp [s]; omega) _))
  have hbc : x.bc ≤ 4 * s ^ 2 + 4 := by
    have := Nat.mul_le_mul (show 4 * (x.t + x.n + 2) ≤ 4 * s by dsimp [s]; omega)
      (show x.b + x.t + 2 ≤ s by dsimp [s]; omega)
    unfold Instance.bc Listing.Elimination.coeffBits
    rw [pow_two]
    nlinarith only [this]
  have hwidth : bits (eliminationScratchBound x : ℕ) + 1 ≤ 11 * s ^ 2 := by
    rw [bitWidth]
    have hsl := Nat.pow_le_pow_left hs 2
    norm_num at hsl
    omega
  have hcost : 6 * (steps * (bits (eliminationScratchBound x : ℕ) + 1) ^ 2) ≤ 58080 * s ^ 7 := by
    refine (Nat.mul_le_mul_left _ (Nat.mul_le_mul hstep (Nat.pow_le_pow_left hwidth _))).trans_eq ?_
    ring
  have hlarge : 16 ≤ s ^ 9 :=
    (by decide : 16 ≤ 2 ^ 9).trans (Nat.pow_le_pow_left hs _)
  have hsmall : 58080 * s ^ 7 ≤ (64 * s ^ 8) ^ 2 := by
    calc
      _ ≤ 65536 * s ^ 7 := Nat.mul_le_mul_right _ (by omega)
      _ = 4096 * (16 * s ^ 7) := by omega
      _ ≤ 4096 * (s ^ 9 * s ^ 7) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hlarge)
      _ = _ := by rw [← pow_add, mul_pow, ← pow_mul]; norm_num
  have hw : 64 * s ^ 8 ≤ Listing.Elimination.wordBits x.t x.n x.b + 1 := by
    unfold Listing.Elimination.wordBits Listing.Elimination.quota
    change 64 * s ^ 8 ≤ 64 + 64 * s ^ 8 + _ + _ + _ + _ + 1
    omega
  have hmeter : (Listing.Elimination.wordBits x.t x.n x.b + 1) ^ 2 ≤ x.elimination.bitTime := by
    let q := Listing.Elimination.quota x.t x.n x.b
    let fuel := q - (Listing.Elimination.runWithFuel x.n x.b x.G).2.val
    let cost := Listing.Elimination.wordCharge x.t x.n x.b
    have hb : x.elimination.bitTime = Listing.Elimination.setup x.t x.n x.b + fuel * cost := rfl
    rw [hb]
    have hprod := Nat.mul_le_mul_right cost (eliminationFuel_spent x.n x.b x.G (quota_ge_three x))
    change 1 * cost ≤ fuel * cost at hprod
    rw [Nat.one_mul] at hprod
    exact le_add_left hprod
  exact (Nat.le_div_iff_mul_le (by decide)).mpr (by
    rw [Nat.mul_comm]
    exact hcost.trans (hsmall.trans ((Nat.pow_le_pow_left hw _).trans hmeter)))

theorem gridRead_wp {x : Instance} {c : Config} {base dst iReg jReg : ℕ}
    (i j : Fin x.t) (A : Grid x.t x.bc) (ar : A.rows = x.t) (ac : A.cols = x.t)
    (placed : Placed listingProgram base
      (Code.Elimination.gridRead dst (reg iReg) (inp 0) (reg jReg)))
    (hpc : c.pc = base) (hs : EliminationState x c) (hA : HoldsGrid x A c)
    (hi : c.mem iReg = i.val) (hj : c.mem jReg = j.val)
    (hiFit : iReg ≤ 512) (hjFit : jReg ≤ 512) (hjReg : jReg ≠ tableOffset)
    (hdst : dst ∈ selectionRegisters) (hdstFit : dst ≤ 512) :
    selWp x c fun steps c' =>
      steps = 3 ∧ c'.pc = base + 3 ∧ c'.current = c.current ∧ c'.records = c.records ∧
      c'.mem dst = (A.words.get
        ⟨i.val * A.cols + j.val, rowIndex_lt (by simp [ar]) (by simp [ac])⟩).val ∧
      ∀ a, a ≠ tableOffset → a ≠ dst → c'.mem a = c.mem a := by
  have hip : i.val < A.rows := by rw [ar]; exact i.isLt
  have hjp : j.val < A.cols := by rw [ac]; exact j.isLt
  let k : Fin (A.rows * A.cols) := ⟨i.val * A.cols + j.val, rowIndex_lt hip hjp⟩
  let addr := (c.mem readTable).toNat + k.val
  have hw :=
    signedBounds ((A.words.get k).property.trans (coefficientCap_le_eliminationScratchBound x))
  have hv := labelFits x
  have hc := candidateFits x
  have ha := grid_address hs hA k
  have haddr : addr < candidateStart x.t x.n := (Finset.mem_Ico.mp ha).2
  have hx := hA.2 k
  have headT : x.input 0 = x.t := rfl
  have hnonneg : 0 ≤ c.mem readTable := by
    obtain ⟨h, _⟩ | ⟨h, _⟩ := bases_values hs hA.1 <;> rw [h] <;> positivity
  have castBase : ((c.mem readTable).toNat : ℤ) = c.mem readTable :=
    Int.toNat_of_nonneg hnonneg
  have hk : k.val = i.val * x.t + j.val := by simp [k, ac]
  have hsize : k.val ≤ eliminationScratchBound x := by dsimp [addr] at haddr; omega
  have hprod : i.val * x.t ≤ eliminationScratchBound x := by omega
  have hdim := (dimensionFits x).1
  have f0 := placed.fetch (i := 0)
    (ins := .compute .mul tableOffset (reg iReg) (inp 0)) rfl
  have f1 := placed.fetch (i := 1)
    (ins := .compute .add tableOffset (reg tableOffset) (reg jReg)) rfl
  have f2 := placed.fetch (i := 2) (ins := .load dst (offsets 0 readTable tableOffset)) rfl
  refine Wp.compute (by rw [hpc]; exact f0) (v := (i.val * x.t : ℕ)) ?_ ?_
    (writeReg _ (by decide)) ?_
  · simp [ArithOp.apply, hi, headT]
  · selection_fit [hi, headT, ← Nat.cast_mul]
  refine Wp.compute (by rw [hpc]; exact f1) (v := (k.val : ℤ)) ?_ ?_
    (writeReg _ (by decide)) ?_
  · simp [ArithOp.apply, Config.write, Function.update_of_ne hjReg, hj, hk]
  · selection_fit [Function.update_of_ne hjReg, hj]
  refine Wp.load (by rw [hpc]; exact f2) (a := addr) ?_ ?_ (writeReg _ hdst) ?_
  · simp (disch := decide) only [Address.val_two, Config.write, Function.update_of_ne,
      Function.update_self, zero_add, addr, Nat.cast_add, castBase]
  · have haRegs (r : ℕ) (hr : r < 132) : addr ≠ r := by
      have hstart := (Finset.mem_Ico.mp ha).1
      unfold eliminationStart at hstart
      omega
    selection_fit [Function.update_of_ne (haRegs tableOffset (by decide)), addr, castBase, hx]
  apply Wp.done
  refine ⟨rfl, by rw [hpc], rfl, rfl, ?_, ?_⟩
  · have hlow := (Finset.mem_Ico.mp ha).1
    have hdj : addr ≠ tableOffset := by
      unfold eliminationStart at hlow
      change addr ≠ 79
      omega
    simpa [Config.write, addr, Function.update_of_ne hdj] using hx
  · intro a ha₁ ha₂
    simp [Config.write, Function.update_of_ne ha₁, Function.update_of_ne ha₂]

theorem keeps_eliminationSpace {x : Instance} {c c' : Config}
    (h : Agrees (selectionCells x) (eliminationScratchBound x) c c') (hs : EliminationSpace x c) :
    EliminationSpace x c' := by
  let A := Phase.elimination.cells x.t x.n
  have hmem (a : ℕ) (ha : a ∉ A) :
      c'.mem a = c.mem a ∧ (a ∈ c'.written ↔ a ∈ c.written) := by
    rcases h a with ha' | ⟨hw, _⟩
    · exact ha'
    · exact False.elim (ha (selectionCells_subset x hw))
  have hwritten : c'.written \ A = c.written \ A := by
    ext a
    simp only [Finset.mem_sdiff]
    by_cases ha : a ∈ A
    · simp [ha]
    · simp [ha, (hmem a ha).2]
  refine ⟨?_, ?_⟩
  · unfold space at *
    change _ + ∑ a ∈ c'.written \ A, cellBits (c'.mem a) ≤ _
    rw [hwritten]
    have e : ∑ a ∈ c.written \ A, cellBits (c'.mem a) =
        ∑ a ∈ c.written \ A, cellBits (c.mem a) := by
      apply Finset.sum_congr rfl
      intro a ha
      rw [(hmem a (Finset.mem_sdiff.mp ha).2).1]
    rw [e]
    exact hs.1
  · intro a ha
    rcases h a with ⟨he, hw⟩ | ⟨_, _, hfit⟩
    · rw [he]
      exact hs.2 a (Finset.mem_inter.mpr
        ⟨hw.mp (Finset.mem_inter.mp ha).1, (Finset.mem_inter.mp ha).2⟩)
    · exact Nat.succ_le_succ ((bits_le_of_mem hfit).trans (width_le_meter x))

theorem startGramFill {x : Instance} {c : Config}
    (hpc : c.pc = Code.Elimination.selectPivots eliminationAt)
    (ht : c.mem gramCells = (x.t * x.t : ℕ)) :
    selWp x c fun steps c' =>
      steps = 2 ∧ c'.mem = Function.update c.mem tableIndex 0 ∧
      c'.pc = (if x.t = 0 then Code.Elimination.startSelection eliminationAt
        else Code.Elimination.readGramEntry eliminationAt) ∧
      c'.current = c.current ∧ c'.records = c.records := by
  have hv := labelFits x
  have hc := candidateFits x
  have ht2 : x.t * x.t ≤ eliminationScratchBound x := by
    simp only [candidateStart, Nat.mul_assoc] at hc
    omega
  have hd : (Code.Elimination.startSelection eliminationAt : ℤ) ≤ eliminationScratchBound x := by
    change (84 : ℤ) ≤ eliminationScratchBound x
    omega
  refine Wp.assign (by rw [hpc]; exact elimination_placed.fetch (i := 32) rfl) ?_
    (writeReg _ (by decide)) ?_
  · selection_fit []
  by_cases hz : x.t = 0
  · refine Wp.jumpIf_pos (by rw [hpc]; exact elimination_placed.fetch (i := 33) rfl) ?_ ?_ ?_
    · selection_cond [ht, hz]
    · selection_fit [ht]
    exact Wp.done (by simp [hz, Config.write])
  · refine Wp.jumpIf_neg (by rw [hpc]; exact elimination_placed.fetch (i := 33) rfl) ?_ ?_ ?_
    · selection_cond [ht, hz]
    · selection_fit [ht]
    exact Wp.done (by simp [hz, Config.write, hpc])

theorem startPivotLoop {x : Instance} {c : Config}
    (hpc : c.pc = Code.Elimination.startSelection eliminationAt) (h : EliminationState x c) :
    selWp x c fun steps c' =>
      steps = 6 ∧ c'.pc = (if x.t = 0 then Code.Elimination.checkRank eliminationAt
        else Code.Elimination.selectRow eliminationAt) ∧ HoldsRows x #[] c' ∧ TableBases c' ∧
      c'.mem readTable = c'.mem firstTableBase ∧
      c'.mem previousPivot = 1 ∧ c'.mem pivotIndex = 0 ∧
      (∀ a, 132 ≤ a → c'.mem a = c.mem a) ∧ c'.current = c.current ∧ c'.records = c.records := by
  have hv := labelFits x
  have ht := (dimensionFits x).1
  have hc := candidateFits x
  have he := h
  obtain ⟨_, _, _, _, _, _, _, hf, hs, _⟩ := h
  have bf : -(eliminationScratchBound x : ℤ) ≤ c.mem firstTableBase ∧
      c.mem firstTableBase ≤ eliminationScratchBound x := by
    rw [hf]
    unfold candidateStart at hc
    omega
  have bs : -(eliminationScratchBound x : ℤ) ≤ c.mem secondTableBase ∧
      c.mem secondTableBase ≤ eliminationScratchBound x := by
    rw [hs]
    simp only [candidateStart, Nat.mul_assoc] at hc
    have e : (2 : ℤ) * (x.t : ℤ) * (x.t : ℤ) = 2 * ((x.t : ℤ) * (x.t : ℤ)) := by ring
    rw [e]
    omega
  have headT : x.input 0 = x.t := rfl
  have hd : (Code.Elimination.checkRank eliminationAt : ℤ) ≤ eliminationScratchBound x := by
    change (129 : ℤ) ≤ eliminationScratchBound x
    omega
  refine Wp.assign (by rw [hpc]; exact elimination_placed.fetch (i := 43) rfl)
    ?_ (writeReg _ (by decide)) ?_
  · selection_fit []
  refine Wp.assign (by rw [hpc]; exact elimination_placed.fetch (i := 44) rfl)
    ?_ (writeReg _ (by decide)) ?_
  · selection_fit []
  refine Wp.assign (by rw [hpc]; exact elimination_placed.fetch (i := 45) rfl)
    ?_ (writeReg _ (by decide)) ?_
  · selection_fit []
  refine Wp.assign (by rw [hpc]; exact elimination_placed.fetch (i := 46) rfl)
    ?_ (writeReg _ (by decide)) ?_
  · selection_fit []
  refine Wp.assign (by rw [hpc]; exact elimination_placed.fetch (i := 47) rfl)
    ?_ (writeReg _ (by decide)) ?_
  · selection_fit []
  by_cases hz : x.t = 0
  · refine Wp.jumpIf_pos (by rw [hpc]; exact elimination_placed.fetch (i := 48) rfl) ?_ ?_ ?_
    · selection_cond [headT, hz]
    · selection_fit [headT]
    apply Wp.done
    simp (disch := (first | decide | omega)) [Config.write, Function.update_of_ne, HoldsRows,
      TableBases, hz]
    exact ⟨fun a => Fin.elim0 a, fun a ha => by
      simp (disch := omega) [Function.update_of_ne, pivotIndex, rank, previousPivot,
        writeTable, readTable]⟩
  · refine Wp.jumpIf_neg (by rw [hpc]; exact elimination_placed.fetch (i := 48) rfl) ?_ ?_ ?_
    · selection_cond [headT, hz]; omega
    · selection_fit [headT]
    apply Wp.done
    simp (disch := (first | decide | omega)) [Config.write, Function.update_of_ne, HoldsRows,
      TableBases, hpc, hz]
    exact ⟨fun a => Fin.elim0 a, fun a ha => by
      simp (disch := omega) [Function.update_of_ne, pivotIndex, rank, previousPivot,
        writeTable, readTable]⟩

theorem advancePivot {x : Instance} {c : Config} (k : Fin x.t)
    (hpc : c.pc = Code.Elimination.nextSelection eliminationAt)
    (hk : c.mem pivotIndex = k.val) :
    selWp x c fun steps c' =>
      steps = 2 ∧ c'.mem = Function.update c.mem pivotIndex (k.val + 1 : ℕ) ∧
      c'.pc = (if k.val + 1 < x.t then Code.Elimination.selectRow eliminationAt
        else Code.Elimination.checkRank eliminationAt) ∧
      c'.current = c.current ∧ c'.records = c.records := by
  have hv := labelFits x
  have ht := (dimensionFits x).1
  have hi := k.isLt
  have headT : x.input 0 = x.t := rfl
  have hd : (Code.Elimination.selectRow eliminationAt : ℤ) ≤ eliminationScratchBound x := by
    change (90 : ℤ) ≤ eliminationScratchBound x
    omega
  refine Wp.compute (by rw [hpc]; exact elimination_placed.fetch (i := 86) rfl)
    (v := (k.val + 1 : ℕ)) ?_ ?_ (writeReg _ (by decide)) ?_
  · simp [ArithOp.apply, hk]
  · selection_fit [hk]
  by_cases h : k.val + 1 < x.t
  · refine Wp.jumpIf_pos (by rw [hpc]; exact elimination_placed.fetch (i := 87) rfl) ?_ ?_ ?_
    · selection_cond [headT, h]; omega
    · selection_fit [headT]
    exact Wp.done (by simp [h, Config.write])
  · refine Wp.jumpIf_neg (by rw [hpc]; exact elimination_placed.fetch (i := 87) rfl) ?_ ?_ ?_
    · selection_cond [headT, h]; omega
    · selection_fit [headT]
    exact Wp.done (by simp [h, hpc, Config.write])

private theorem squareFits (x : Instance) : x.t * x.t ≤ eliminationScratchBound x := by
  have h := candidateFits x
  simp only [candidateStart, Nat.mul_assoc] at h
  omega

theorem gridIndices_wp {x : Instance} {c : Config} {base : ℕ}
    (k : Fin (x.t * x.t))
    (placed : Placed listingProgram base
      (Code.Elimination.gridIndices tableRow tableColumn (inp 0)))
    (hpc : c.pc = base) (hk : c.mem tableIndex = k.val) :
    selWp x c fun steps c' =>
      steps = 2 ∧ c'.pc = base + 2 ∧ c'.current = c.current ∧ c'.records = c.records ∧
      c'.mem = Function.update (Function.update c.mem tableRow (k.val / x.t : ℕ))
        tableColumn (k.val % x.t : ℕ) := by
  have hlabel := labelFits x
  have hd := (dimensionFits x).1
  have hs := squareFits x
  have hi := k.isLt
  obtain ⟨hdiv, hmod, _⟩ := cellIndices k
  have hposN : x.t ≠ 0 := by omega
  have hdivFit : k.val / x.t ≤ eliminationScratchBound x := hdiv.le.trans hd
  have hdiv0 : 0 ≤ (k.val : ℤ) / (x.t : ℤ) := Int.ediv_nonneg (by positivity) (by positivity)
  have headT : x.input 0 = x.t := rfl
  have f0 := placed.fetch (i := 0) (ins := .compute .div tableRow (reg tableIndex) (inp 0)) rfl
  have f1 := placed.fetch (i := 1) (ins := .compute .mod tableColumn (reg tableIndex) (inp 0)) rfl
  refine Wp.compute (by rw [hpc]; exact f0) (v := (k.val / x.t : ℕ)) ?_ ?_
    (writeReg _ (by decide)) ?_
  · simp [ArithOp.apply, headT, hk, hposN]
  · selection_fit [headT, hk, ← Int.natCast_ediv, ← Int.natCast_emod]
  refine Wp.compute (by rw [hpc]; exact f1) (v := (k.val % x.t : ℕ)) ?_ ?_
    (writeReg _ (by decide)) ?_
  · simp (disch := decide) [ArithOp.apply, Config.write, Function.update_of_ne, headT, hk, hposN]
  · selection_fit [headT, hk, ← Int.natCast_ediv, ← Int.natCast_emod]
  exact Wp.done ⟨rfl, by rw [hpc], rfl, rfl, rfl⟩

theorem gridFill_wp {x : Instance} {c : Config} {base body arReg wReg addrBase : ℕ}
    (k : Fin (x.t * x.t)) (w : Word x.bc)
    (placed : Placed listingProgram base
      (Code.Elimination.fill arReg wReg (reg gramCells) body))
    (hpc : c.pc = base) (hk : c.mem tableIndex = k.val) (hw : c.mem wReg = w.val)
    (hb : c.mem arReg = addrBase) (ht : c.mem gramCells = (x.t * x.t : ℕ))
    (hbody : body ≤ 512) (har : arReg ≤ 512) (hwr : wReg ≤ 512)
    (ha : addrBase + k.val ∈ Phase.elimination.arrays x.t x.n) :
    selWp x c fun steps c' =>
      steps = 3 ∧ c'.pc = (if k.val + 1 < x.t * x.t then body else base + 3) ∧
      c'.mem = Function.update (Function.update c.mem (addrBase + k.val) w.val)
        tableIndex (k.val + 1 : ℕ) ∧
      c'.current = c.current ∧ c'.records = c.records := by
  have hlabel := labelFits x
  have hd := candidateFits x
  have hs := squareFits x
  have hi := k.isLt
  have bw := signedBounds (w.property.trans (coefficientCap_le_eliminationScratchBound x))
  have ⟨al, au⟩ := Finset.mem_Ico.mp ha
  have al' : 132 ≤ addrBase + k.val := by unfold eliminationStart at al; omega
  have hab : (offsets 0 arReg tableIndex).val c.mem = (addrBase + k.val : ℕ) := by simp [hb, hk]
  have f0 := placed.fetch (i := 0) (ins := .store (offsets 0 arReg tableIndex) (reg wReg)) rfl
  have f1 := placed.fetch (i := 1) (ins := .compute .add tableIndex (reg tableIndex) (lit 1)) rfl
  have f2 := placed.fetch (i := 2) (ins := .jumpIf .lt (reg tableIndex) (reg gramCells) body) rfl
  refine Wp.store (by rw [hpc]; exact f0) hab ?_ (writeArray _ ha) ?_
  · selection_fit [hb, hk, hw, Nat.cast_add]
  have hindex : tableIndex ≠ addrBase + k.val := by change 71 ≠ _; omega
  have hcount : gramCells ≠ addrBase + k.val := by change 64 ≠ _; omega
  refine Wp.compute (by rw [hpc]; exact f1) (v := (k.val + 1 : ℕ)) ?_ ?_
    (writeReg _ (by decide)) ?_
  · simp [ArithOp.apply, Config.write, Function.update_of_ne hindex, hk, hw]
  · selection_fit [Function.update_of_ne hindex, hk]
  by_cases hlt : k.val + 1 < x.t * x.t
  · refine Wp.jumpIf_pos (by rw [hpc]; exact f2) ?_ ?_ ?_
    · selection_cond [Function.update_of_ne hcount, ht, hlt]; omega
    · selection_fit [Function.update_of_ne hcount, ht]
    exact Wp.done (by simp [hlt, Config.write, hw])
  · refine Wp.jumpIf_neg (by rw [hpc]; exact f2) ?_ ?_ ?_
    · selection_cond [Function.update_of_ne hcount, ht, hlt]; omega
    · selection_fit [Function.update_of_ne hcount, ht]
    exact Wp.done (by simp [hlt, Config.write, hpc, hw])

theorem subblock {base start : ℕ} {code : Program}
    (hbase : base = eliminationAt + start)
    (h : ∀ i < code.length, eliminationBlock[start + i]? = code[i]?) :
    Placed listingProgram base code := by
  intro i hi
  have e := h i hi
  cases he : code[i]? with
  | none => simp [List.getElem?_eq_getElem hi] at he
  | some ins =>
    rw [hbase, Nat.add_assoc]
    exact elimination_placed.fetch (e.trans he)

private theorem gramReadIndices :
    Placed listingProgram (Code.Elimination.readGramEntry eliminationAt)
      (Code.Elimination.gridIndices tableRow tableColumn (inp 0)) :=
  subblock rfl (by intro i hi; change i < 2 at hi; interval_cases i <;> rfl)

private theorem gramFillStore :
    Placed listingProgram (eliminationAt + 40)
      (Code.Elimination.fill firstTableBase workZ (reg gramCells)
        (Code.Elimination.readGramEntry eliminationAt)) :=
  subblock rfl (by intro i hi; change i < 3 at hi; interval_cases i <;> rfl)

private theorem gramLoad_wp {x : Instance} {c : Config} (k : Fin (x.t * x.t))
    (hpc : c.pc = eliminationAt + 36) (hs : EliminationState x c)
    (hr : c.mem tableRow = (k.val / x.t : ℕ)) (hc : c.mem tableColumn = (k.val % x.t : ℕ)) :
    selWp x c fun steps c' =>
      steps = 4 ∧ c'.pc = eliminationAt + 40 ∧ c'.mem workZ = (gramCell x k).val ∧
      c'.current = c.current ∧ c'.records = c.records ∧
      (∀ a, a ≠ workX → a ≠ workZ → c'.mem a = c.mem a) := by
  obtain ⟨_, _, _, hp, hn, _⟩ := hs
  obtain ⟨hdiv, hmod, hidx⟩ := cellIndices k
  let i : Fin x.t := ⟨k.val / x.t, hdiv⟩
  let j : Fin x.t := ⟨k.val % x.t, hmod⟩
  have hlabel := labelFits x
  have hcap : (2 : ℤ) ^ x.bc ≤ (eliminationScratchBound x : ℤ) := by
    exact_mod_cast coefficientCap_le_eliminationScratchBound x
  have hcap0 : (0 : ℤ) ≤ 2 ^ x.bc := by positivity
  have hdim := (dimensionFits x).1
  have hsq := squareFits x
  have hnext : 4 + k.val ≤ eliminationScratchBound x := by
    have h := candidateFits x
    simp only [candidateStart, eliminationStart, Nat.mul_assoc] at h
    have hk := k.isLt
    omega
  have hpart : k.val / x.t * x.t ≤ eliminationScratchBound x := by omega
  have hdiv0 : 0 ≤ (k.val : ℤ) / (x.t : ℤ) := Int.ediv_nonneg (by positivity) (by positivity)
  have headT : x.input 0 = x.t := rfl
  have pw := gramWord x i j
  have hw := signedBounds (pw.trans (coefficientCap_le_eliminationScratchBound x))
  have hpart' : (i.val : ℤ) * (x.t : ℤ) ≤ eliminationScratchBound x := by
    push_cast at hpart ⊢
    exact_mod_cast hpart
  have haddr' : (4 : ℤ) + (k.val / x.t : ℕ) * (x.t : ℤ) + (k.val % x.t : ℕ) = (4 + k.val : ℕ) := by
    exact_mod_cast (by omega : 4 + k.val / x.t * x.t + k.val % x.t = 4 + k.val)
  have hword : -(2 : ℤ) ^ x.bc ≤ x.G i j ∧ x.G i j ≤ (2 : ℤ) ^ x.bc := by
    exact_mod_cast signedBounds pw
  have haddr : 4 + i.val * x.t + j.val = 4 + k.val := by
    rw [Nat.add_assoc]; exact congrArg (4 + ·) hidx
  have hinput : x.input (4 + k.val) = x.G i j := by
    rw [← haddr]
    exact inputArray_gram x.n x.D x.B x.G i j
  refine Wp.compute (by rw [hpc]; exact elimination_placed.fetch (i := 36) rfl)
    (v := (k.val / x.t * x.t : ℕ)) ?_ ?_ (writeReg _ (by decide)) ?_
  · simp [ArithOp.apply, hr, headT]
  · selection_fit [hr, headT, Nat.cast_mul, ← Int.natCast_ediv]
  refine Wp.loadInput (by rw [hpc]; exact elimination_placed.fetch (i := 37) rfl)
    (a := 4 + k.val) ?_ ?_ (writeReg _ (by decide)) ?_
  · simp (disch := decide) only [Address.val_two, Config.write, Function.update_self,
      Function.update_of_ne, hc, Nat.cast_mul]
    exact haddr'
  · selection_fit [hc, hinput, haddr', Nat.cast_mul, Nat.cast_add]
  refine Wp.jumpIf_neg (by rw [hpc]; exact elimination_placed.fetch (i := 38) rfl) ?_ ?_ ?_
  · selection_cond [hp, hinput, not_lt_of_ge hword.2]
  · selection_fit [hp, hinput]
  refine Wp.jumpIf_neg (by rw [hpc]; exact elimination_placed.fetch (i := 39) rfl) ?_ ?_ ?_
  · selection_cond [hn, hinput, not_lt_of_ge hword.1]
  · selection_fit [hn, hinput]
  apply Wp.done
  refine ⟨rfl, by rw [hpc], ?_, rfl, rfl, ?_⟩
  · simpa [Config.write, gramCell, i, j] using hinput
  · intro a hax haz
    simp [Config.write, Function.update_of_ne hax, Function.update_of_ne haz]

theorem withState {x : Instance} {c : Config} {Q : ℕ → Config → Prop}
    (h : selWp x c Q) : selWp x c (fun steps c' => Q steps c' ∧
      Agrees (selectionCells x) (eliminationScratchBound x) c c') := by
  obtain ⟨steps, c', run, hQ⟩ := h
  refine ⟨steps, c', run, hQ, ?_⟩
  have hh := run.agrees steps le_rfl
  rw [run.iterate] at hh
  exact hh

private theorem gramFillCell {x : Instance} {c : Config} (k : Fin (x.t * x.t))
    (hpc : c.pc = Code.Elimination.readGramEntry eliminationAt) (hs : EliminationState x c)
    (hk : c.mem tableIndex = k.val) :
    selWp x c fun steps c' =>
      steps = 9 ∧
      c'.pc = (if k.val + 1 < x.t * x.t then Code.Elimination.readGramEntry eliminationAt
        else Code.Elimination.startSelection eliminationAt) ∧
      c'.mem tableIndex = (k.val + 1 : ℕ) ∧
      c'.mem (firstTableStart x + k.val) = (gramCell x k).val ∧
      (∀ a, 132 ≤ a → a ≠ firstTableStart x + k.val → c'.mem a = c.mem a) ∧
      c'.current = c.current ∧ c'.records = c.records := by
  refine (withState (gridIndices_wp k gramReadIndices hpc hk)).bind ?_
  rintro t₁ c₁ ⟨⟨rfl, hp₁, hcur₁, hrec₁, hm₁⟩, hkeep₁⟩
  have hs₁ := keeps_eliminationState hkeep₁ hs
  have hr : c₁.mem tableRow = (k.val / x.t : ℕ) := by
    rw [hm₁]
    simp (disch := decide) [Function.update_of_ne]
  have hc : c₁.mem tableColumn = (k.val % x.t : ℕ) := by rw [hm₁]; simp
  refine (withState (gramLoad_wp k hp₁ hs₁ hr hc)).bind ?_
  rintro t₂ c₂ ⟨⟨rfl, hp₂, hw₂, hcur₂, hrec₂, hm₂⟩, hkeep₂⟩
  have hs₂ := keeps_eliminationState hkeep₂ hs₁
  obtain ⟨_, _, _, _, _, hcount, _, hbase, _⟩ := hs₂
  have hi : c₂.mem tableIndex = k.val := by
    rw [hm₂ _ (by decide) (by decide), hm₁]
    simp (disch := decide) [Function.update_of_ne, hk]
  have hb : c₂.mem firstTableBase = (firstTableStart x : ℕ) := by
    simpa [firstTableStart] using hbase
  have ht : c₂.mem gramCells = (x.t * x.t : ℕ) := by exact_mod_cast hcount
  have ha := firstTable_address x (k.isLt.trans_le (by rw [Nat.mul_assoc]; omega))
  refine (gridFill_wp k (gramCell x k) gramFillStore hp₂ hi hw₂ hb ht
    (by decide) (by decide) (by decide) ha).mono ?_
  rintro t₃ c₃ ⟨rfl, hp₃, hm₃, hcur₃, hrec₃⟩
  have haddr := (Finset.mem_Ico.mp ha).1
  unfold eliminationStart at haddr
  have hne : firstTableStart x + k.val ≠ tableIndex := by change _ ≠ 71; omega
  refine ⟨rfl, hp₃, ?_, ?_, ?_, hcur₃.trans (hcur₂.trans hcur₁),
    hrec₃.trans (hrec₂.trans hrec₁)⟩
  · rw [hm₃, Function.update_self]
  · simp [hm₃, Function.update_of_ne hne]
  · intro a hal hne'
    have hworkX : a ≠ workX := by change a ≠ 56; omega
    have hworkZ : a ≠ workZ := by change a ≠ 74; omega
    rw [hm₃, Function.update_of_ne (show a ≠ tableIndex from by change a ≠ 71; omega),
      Function.update_of_ne hne', hm₂ _ hworkX hworkZ, hm₁]
    simp (disch := omega) [Function.update_of_ne, tableColumn, tableRow]

/-- Invariant asserting that the first `count` cells at `dst` hold the computed words of `f`. -/
@[expose]
def fillPrefix {x : Instance} (f : Fin (x.t * x.t) → Option (Word x.bc))
    (dst count : ℕ) (c : Config) : Prop :=
  ∀ i : Fin (x.t * x.t), i.val < count →
    ∃ w, f i = some w ∧ c.mem (dst + i.val) = w.val

theorem fillLoop {x : Instance} (f : Fin (x.t * x.t) → Option (Word x.bc))
    (dst body done limit : ℕ) (keep : Config → Prop)
    (hstep : ∀ (i : Fin (x.t * x.t)) (c : Config),
      c.pc = body → c.mem tableIndex = (i.val : ℤ) → keep c →
      selWp x c fun steps c' =>
        steps ≤ limit ∧ c'.current = c.current ∧ c'.records = c.records ∧
        match f i with
        | none => c'.pc = Code.Elimination.rejected eliminationAt
        | some w =>
          c'.pc = (if i.val + 1 < x.t * x.t then body else done) ∧
          c'.mem tableIndex = (i.val + 1 : ℕ) ∧ c'.mem (dst + i.val) = w.val ∧
          (∀ j : Fin (x.t * x.t), j.val < i.val →
            c'.mem (dst + j.val) = c.mem (dst + j.val)) ∧ keep c')
    (i : ℕ) (hi : i ≤ x.t * x.t) (c : Config)
    (hpc : c.pc = if i < x.t * x.t then body else done) (hc : c.mem tableIndex = i)
    (hf : fillPrefix f dst i c) (hkeep : keep c) :
    selWp x c fun steps c' =>
      steps ≤ limit * (x.t * x.t - i) ∧ c'.current = c.current ∧ c'.records = c.records ∧
      match Vector.ofFnM f with
      | none => c'.pc = Code.Elimination.rejected eliminationAt
      | some values =>
        c'.pc = done ∧ keep c' ∧
        ∀ j : Fin (x.t * x.t), c'.mem (dst + j.val) = (values.get j).val := by
  by_cases hlt : i < x.t * x.t
  · let k : Fin (x.t * x.t) := ⟨i, hlt⟩
    have hentry : c.pc = body := by simpa [hlt] using hpc
    refine (hstep k c hentry hc hkeep).bind ?_
    intro steps c' ⟨hst, hcur, hrec, hpost⟩
    cases hvalue : f k with
    | none =>
      have hm : Vector.ofFnM f = none := by
        cases hvec : Vector.ofFnM f with
        | none => rfl
        | some values =>
          have e := ((EliminationOption.ofFnM_some_iff f values).mp hvec) k
          rw [hvalue] at e
          contradiction
      have hm' : 1 ≤ x.t * x.t - i := by omega
      exact Wp.done ⟨(by simpa using hst.trans (by simpa using Nat.mul_le_mul_left limit hm')),
        hcur, hrec, by simpa [hm, hvalue] using hpost⟩
    | some w =>
      simp only [hvalue] at hpost
      obtain ⟨hp', hidx, hdst, hprev, hk'⟩ := hpost
      have hpre' : fillPrefix f dst (i + 1) c' := by
        intro j hj
        by_cases e : j.val = i
        · have ej : j = k := Fin.ext e
          subst j
          exact ⟨w, hvalue, hdst⟩
        · obtain ⟨u, hu, hv⟩ := hf j (by omega)
          exact ⟨u, hu, (hprev j (by change j.val < i; omega)).trans hv⟩
      refine (fillLoop f dst body done limit keep hstep (i + 1) (by omega) c'
        hp' hidx hpre' hk').mono ?_
      intro steps' c'' ⟨ht', hcur', hrec', hp''⟩
      have hrem : x.t * x.t - i = (x.t * x.t - (i + 1)) + 1 := by omega
      refine ⟨?_, hcur'.trans hcur, hrec'.trans hrec, hp''⟩
      rw [hrem, Nat.mul_succ]
      omega
  · have he : i = x.t * x.t := by omega
    have hp : c.pc = done := by simpa [hlt] using hpc
    let values := Vector.ofFn (fun j : Fin (x.t * x.t) => (f j).getD (Word.zero x.bc))
    have hw (j : Fin (x.t * x.t)) : f j = some (values.get j) ∧
        c.mem (dst + j.val) = (values.get j).val := by
      obtain ⟨u, hu, hm⟩ := hf j (by rw [he]; exact j.isLt)
      have hv : values.get j = u := by
        change (Vector.ofFn _)[j.val] = u
        simp [hu]
      exact ⟨by rw [hv]; exact hu, by rw [hv]; exact hm⟩
    have hv := (EliminationOption.ofFnM_some_iff f values).mpr (fun j => (hw j).1)
    exact Wp.done ⟨Nat.zero_le _, rfl, rfl, by rw [hv]; exact ⟨hp, hkeep, fun j => (hw j).2⟩⟩
termination_by x.t * x.t - i
decreasing_by omega

theorem gramFillLoop {x : Instance} {c : Config}
    (hpc : c.pc = if 0 < x.t * x.t then Code.Elimination.readGramEntry eliminationAt
      else Code.Elimination.startSelection eliminationAt)
    (hidx : c.mem tableIndex = 0) (hs : EliminationState x c) :
    selWp x c fun steps c' =>
      steps ≤ 9 * (x.t * x.t) ∧ c'.current = c.current ∧ c'.records = c.records ∧
      c'.pc = Code.Elimination.startSelection eliminationAt ∧
      ∀ j : Fin (x.t * x.t), c'.mem (firstTableStart x + j.val) = (gramCell x j).val := by
  let f (i : Fin (x.t * x.t)) := some (gramCell x i)
  have hv : Vector.ofFnM f = some (Vector.ofFn (gramCell x)) :=
    (EliminationOption.ofFnM_some_iff _ _).mpr fun i => by
      change f i = some (Vector.ofFn (gramCell x))[i.val]
      simp [f]
  refine (fillLoop f (firstTableStart x) _ _ 9 (EliminationState x) ?_ 0 (Nat.zero_le _) c
    hpc hidx (by simp [fillPrefix]) hs).mono ?_
  · intro i c' hp hi hs'
    refine (withState (gramFillCell i hp hs' hi)).mono ?_
    rintro steps c'' ⟨⟨rfl, hp', hi', hv', hkeep, hcur, hrec⟩, hwrites⟩
    refine ⟨le_rfl, hcur, hrec, hp', hi', hv', ?_, keeps_eliminationState hwrites hs'⟩
    intro j hj
    apply hkeep
    · have : 132 ≤ eliminationStart x.n := by unfold eliminationStart; omega
      unfold firstTableStart
      omega
    · omega
  · intro steps c' ⟨hsteps, hcur, hrec, h⟩
    rw [hv] at h
    refine ⟨by simpa using hsteps, hcur, hrec, h.1, ?_⟩
    intro j
    have hh := h.2.2 j
    change c'.mem (firstTableStart x + j.val) = ((Vector.ofFn (gramCell x))[j.val]).val at hh
    rwa [Vector.getElem_ofFn] at hh

end SelectionProof

end HadamardCount.Listing.Machine
