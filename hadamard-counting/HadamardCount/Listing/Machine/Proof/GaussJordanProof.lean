/-
Copyright (c) 2026 Benedek Blackthorn. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HadamardCount.Listing.Machine.Contracts
import HadamardCount.Listing.Machine.Proof.EliminationSetup
import HadamardCount.Listing.Machine.Proof.Selection
import HadamardCount.Listing.Machine.Tactic

/-!
# Fraction-free Gauss-Jordan elimination on the machine

A pass reads a pivot from the current table. A nonpositive pivot or a failed cell
update ends elimination early. A successful pass fills the other table in row order,
retaining the pivot row and clearing the other entries in its column.
-/

public section

namespace HadamardCount.Listing.Machine

open Code Code.Reg Instructions
open Listing.Elimination (Grid Word)

namespace GaussJordan

private def V (x : Instance) : ℕ := eliminationScratchBound x + 1024 + candidateStart x.t x.n
private abbrev stride (x : Instance) : ℕ := 2 * x.t * x.t

private def Buffers (x : Instance) (a b : ℕ) : Prop :=
  (a = firstTableStart x ∧ b = secondTableStart x) ∨
    (a = secondTableStart x ∧ b = firstTableStart x)

private theorem Buffers.swap {x : Instance} {a b : ℕ} (h : Buffers x a b) : Buffers x b a :=
  h.elim (fun ⟨ha, hb⟩ => Or.inr ⟨hb, ha⟩) (fun ⟨ha, hb⟩ => Or.inl ⟨hb, ha⟩)

private theorem buffer_bounds {x : Instance} {a b : ℕ} (h : Buffers x a b) :
    firstTableStart x ≤ a ∧ a + stride x ≤ candidateStart x.t x.n ∧
      firstTableStart x ≤ b ∧ b + stride x ≤ candidateStart x.t x.n := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    simp only [firstTableStart, secondTableStart, stride, candidateStart, Nat.mul_assoc] <;>
    omega

private theorem buffer_disjoint {x : Instance} {a b i j : ℕ} (h : Buffers x a b)
    (hi : i < stride x) (hj : j < stride x) : a + i ≠ b + j := by
  unfold stride at hi hj
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> unfold secondTableStart <;> omega

private theorem cells_le {x : Instance} (A : Grid x.t x.bc) :
    A.rows * A.cols ≤ stride x := by
  simpa only [A.words.size_toArray] using A.cells

private abbrev entry {x : Instance} (A : Grid x.t x.bc) (i j : ℕ)
    (hi : i < A.rows) (hj : j < A.cols) : Word x.bc :=
  A.words.get ⟨i * A.cols + j, rowIndex_lt hi hj⟩

private theorem read_eq {x : Instance} (A : Grid x.t x.bc) (i j : ℕ)
    (hi : i < A.rows) (hj : j < A.cols) :
    EliminationOption.read A i j = some (entry A i j hi hj) := by
  simp [EliminationOption.read, hi, hj, rowIndex_lt hi hj]

private theorem word_range {b : ℕ} (w : Word b) :
    -((2 : ℤ)^b) ≤ w.val ∧ w.val ≤ (2 : ℤ)^b := by
  have h : (w.val.natAbs : ℤ) ≤ (2 : ℤ)^b := by exact_mod_cast w.property
  omega

private theorem fetch {c : Config} {j : ℕ} {ins : Instruction}
    (hp : c.pc = eliminationAt + j) (hi : eliminationBlock[j]? = some ins) :
    listingProgram[c.pc]? = some ins :=
  hp ▸ elimination_placed.fetch hi

private abbrev Run (x : Instance) (c : Config) (A : Finset ℕ) :=
  Wp listingProgram x.input (V x) A c

private theorem Runs.widen {x : Instance} {A B : Finset ℕ} {c d : Config} {k : ℕ}
    (h : Runs listingProgram x.input (V x) A c k d) (hab : A ⊆ B) :
    Runs listingProgram x.input (V x) B c k d := by
  induction h with
  | refl => exact .refl _
  | cons hf hw ha hs _ ih => exact .cons hf hw (fun a h => hab (ha a h)) hs ih

private theorem Run.widen {x : Instance} {A B : Finset ℕ} {c : Config}
    {Q : ℕ → Config → Prop} (h : Run x c A Q) (hab : A ⊆ B) : Run x c B Q := by
  obtain ⟨k, d, hr, hq⟩ := h
  exact ⟨k, d, Runs.widen hr hab, hq⟩

private theorem Run.kept {x : Instance} {A : Finset ℕ} {c : Config}
    {Q : ℕ → Config → Prop} (h : Run x c A Q) :
    Run x c A fun k d => Q k d ∧ ∀ a ∉ A, d.mem a = c.mem a := by
  obtain ⟨k, d, hr, hq⟩ := h
  exact ⟨k, d, hr, hq, fun _ => hr.mem_eq_of_notMem⟩

private theorem fixed_width (x : Instance) : (1024 : ℤ) ≤ V x := by
  have h : 1024 ≤ V x := by unfold V; omega
  exact_mod_cast h

private theorem address_width (x : Instance) : (candidateStart x.t x.n : ℤ) ≤ V x := by
  have h : candidateStart x.t x.n ≤ V x := by unfold V; omega
  exact_mod_cast h

private theorem cap_width (x : Instance) : (2 : ℤ)^x.bc ≤ V x := by
  have h : eliminationScratchBound x ≤ V x := by unfold V; omega
  exact_mod_cast (coefficientCap_le_eliminationScratchBound x).trans h

private theorem firstTableStart_ge_128 (x : Instance) : 128 ≤ firstTableStart x := by
  simp only [firstTableStart, eliminationStart]
  omega

private theorem gridRead_placed {j : ℕ} {dest i c : ℕ}
    (h : (eliminationBlock.drop j).take 3 =
      Code.Elimination.gridRead dest (reg i) (reg augmentedColumns) (reg c)) :
    Placed listingProgram (eliminationAt + j)
      (Code.Elimination.gridRead dest (reg i) (reg augmentedColumns) (reg c)) := by
  intro k hk
  have hk' : k < 3 := hk
  rw [Nat.add_assoc, elimination_placed]
  · rw [← List.getElem?_drop, ← List.getElem?_take_of_lt hk', h]
  · have hs := congrArg List.length h
    simp only [List.length_take, List.length_drop] at hs
    change min 3 (eliminationBlock.length - j) = 3 at hs
    omega

private theorem run_gridRead {x : Instance} {S : Finset ℕ} {c : Config}
    {dest ireg jreg : ℕ} {a i j cols : ℕ} {v : Word x.bc}
    (hplace : Placed listingProgram c.pc
      (Code.Elimination.gridRead dest (reg ireg) (reg augmentedColumns) (reg jreg)))
    (hdest : dest ∈ S) (hoff : tableOffset ∈ S) (hreg : jreg ≠ tableOffset)
    (hir : ireg ≤ 1024) (hjr : jreg ≤ 1024) (hdr : dest ≤ 1024)
    (hi : c.mem ireg = i) (hj : c.mem jreg = j)
    (hc : c.mem augmentedColumns = cols) (ha : c.mem readTable = a)
    (hv : c.mem (a + (i * cols + j)) = v.val)
    (hmin : 128 ≤ a) (hbound : a + (i * cols + j) ≤ candidateStart x.t x.n)
    (hib : i ≤ candidateStart x.t x.n) (hcb : cols ≤ candidateStart x.t x.n) :
    Run x c S fun k d => k = 3 ∧
      d = { (c.write tableOffset ((i * cols + j : ℕ) : ℤ)).write dest v.val with
        pc := c.pc + 3 } := by
  have hW := fixed_width x
  have hA := address_width x
  have hC := cap_width x
  obtain ⟨hv₁, hv₂⟩ := word_range v
  have hbound' : (a : ℤ) + ((i : ℤ) * cols + j) ≤ (candidateStart x.t x.n : ℤ) := by
    exact_mod_cast hbound
  have hiz : (i : ℤ) ≤ (candidateStart x.t x.n : ℤ) := by exact_mod_cast hib
  have hcz : (cols : ℤ) ≤ (candidateStart x.t x.n : ℤ) := by exact_mod_cast hcb
  have hir' : (ireg : ℤ) ≤ 1024 := by exact_mod_cast hir
  have hjr' : (jreg : ℤ) ≤ 1024 := by exact_mod_cast hjr
  have hdr' : (dest : ℤ) ≤ 1024 := by exact_mod_cast hdr
  refine Wp.compute hplace.head rfl ?_ hoff ?_
  · fits [hi, hc]
  norm [hi, hc]
  refine Wp.compute hplace.tail.head rfl ?_ hoff ?_
  · fits [hj, hreg]
  norm [hj, hreg]
  have hne : a + (i * cols + j) ≠ tableOffset := by
    change a + (i * cols + j) ≠ 79
    omega
  have hrne : readTable ≠ tableOffset := by decide
  refine Wp.load (a := a + (i * cols + j)) hplace.tail.tail.head ?_ ?_ hdest ?_
  · norm [ha, hrne, zero_add, Nat.cast_add, Nat.cast_mul]
  · fits [ha, hv, hne, hrne, zero_add, Nat.cast_add, Nat.cast_mul]
  refine Wp.done ⟨rfl, ?_⟩
  simp [Config.write, hv, hne, Nat.cast_add, Nat.cast_mul, Nat.add_assoc]

private abbrev storeAt := Code.Elimination.writeGaussJordanCell eliminationAt
private abbrev cellAt := Code.Elimination.gaussJordanCell eliminationAt
private abbrev stepAt := Code.Elimination.gaussJordanStep eliminationAt
private abbrev coefficientAt := Code.Elimination.startCoefficients eliminationAt
private abbrev startAt := Code.Elimination.startGaussJordan eliminationAt

private def quotientRegisters : Finset ℕ := {workY, workZ, remainder, quotientValue}

private def quotient (b : ℕ) (p v a c d : Word b) : Option (Word b) :=
  let z := p.val * v.val - a.val * c.val
  if d.val = 0 ∨ z % d.val ≠ 0 then none else EliminationOption.word b (z / d.val)

private def ValueAt {x : Instance} (success : ℕ) (q : Option (Word x.bc)) (c : Config) : Prop :=
  match q with
  | none => c.pc = eliminationRejectAt
  | some w => c.pc = success ∧ c.mem quotientValue = w.val

/-- The exact quotient uses the two coefficient caps and stops before the store on rejection. -/
private def ExactQuotientBlock (x : Instance) : Prop :=
  ∀ (c : Config) (p v a b d : Word x.bc), c.pc = eliminationAt + 129 →
    c.mem pivot = p.val → c.mem workX = v.val → c.mem workA = a.val →
    c.mem workC = b.val → c.mem previousPivot = d.val →
    c.mem positiveCap = (2 : ℤ)^x.bc → c.mem negativeCap = -(2 : ℤ)^x.bc →
    Run x c quotientRegisters fun k c' =>
      k ≤ 9 ∧ PreservesRecord c c' ∧ ValueAt (eliminationAt + 138) (quotient x.bc p v a b d) c'

private def readRegisters : Finset ℕ := {workX, workA, workC, tableOffset, quotientValue}
private def valueRegisters : Finset ℕ := readRegisters ∪ quotientRegisters
private def cellRegisters : Finset ℕ := {tableIndex, tableRow, tableColumn} ∪ valueRegisters

private def GridAt {x : Instance} (A : Grid x.t x.bc) (a : ℕ) (c : Config) : Prop :=
  ∀ k : Fin (A.rows * A.cols), c.mem (a + k.val) = (A.words.get k).val

private theorem gridAt_entry {x : Instance} {A : Grid x.t x.bc} {a i j : ℕ} {c : Config}
    (h : GridAt A a c) (hi : i < A.rows) (hj : j < A.cols) :
    c.mem (a + (i * A.cols + j)) = (entry A i j hi hj).val :=
  h ⟨_, rowIndex_lt hi hj⟩

private theorem bounds_for_read {x : Instance} {A : Grid x.t x.bc} {a i j : ℕ}
    (hbase : 128 ≤ a) (ha : a + stride x ≤ candidateStart x.t x.n)
    (hi : i < A.rows) (hj : j < A.cols) :
    128 ≤ a ∧ a + (i * A.cols + j) ≤ candidateStart x.t x.n ∧
      i ≤ candidateStart x.t x.n ∧ A.cols ≤ candidateStart x.t x.n := by
  have hk := (rowIndex_lt hi hj).trans_le (cells_le A)
  have hr := A.rowBound
  have hc := A.colBound
  have ht : x.t ≤ candidateStart x.t x.n := by simp [candidateStart]; omega
  have ht' : 2 * x.t ≤ candidateStart x.t x.n := by simp [candidateStart]
  omega

private theorem GridAt.write_reg {x : Instance} {A : Grid x.t x.bc} {a u : ℕ} {v : ℤ}
    {c : Config} (h : GridAt A a c) (ha : 128 ≤ a) (hu : u < 128) :
    GridAt A a (c.write u v) := by
  intro k
  simpa [Config.write, Function.update_of_ne (show a + k.val ≠ u by omega)] using h k

private theorem updated_eq {x : Instance} (A : Grid x.t x.bc) (k i j : ℕ)
    (hk₁ : k < A.rows) (hk₂ : k < A.cols) (hi : i < A.rows) (hj : j < A.cols)
    (p d : Word x.bc) :
    EliminationOption.update A k p d i j =
      quotient x.bc p (entry A i j hi hj) (entry A i k hi hk₂) (entry A k j hk₁ hj) d := by
  simp only [EliminationOption.update, read_eq A i j hi hj, read_eq A i k hi hk₂,
    read_eq A k j hk₁ hj, quotient, Option.bind_some, bind]

private def cellValue {x : Instance} (A : Grid x.t x.bc) (k : ℕ) (p d : Word x.bc)
    (i j : ℕ) : Option (Word x.bc) :=
  if i = k then EliminationOption.read A i j
  else if j = k then some (Word.zero x.bc)
  else EliminationOption.update A k p d i j

private theorem run_read_at {x : Instance} {A : Grid x.t x.bc} {c : Config} {S : Finset ℕ}
    {pc dest ir jr a i j : ℕ} (hpc : c.pc = eliminationAt + pc)
    (hcode : (eliminationBlock.drop pc).take 3 =
      Code.Elimination.gridRead dest (reg ir) (reg augmentedColumns) (reg jr))
    (hdest : dest ∈ S) (hoff : tableOffset ∈ S) (hreg : jr ≠ tableOffset)
    (hir : ir ≤ 1024) (hjr : jr ≤ 1024) (hdr : dest ≤ 1024)
    (hia : i < A.rows) (hja : j < A.cols)
    (hi : c.mem ir = i) (hj : c.mem jr = j)
    (hc : c.mem augmentedColumns = A.cols) (ha : c.mem readTable = a)
    (hg : GridAt A a c) (hbase : 128 ≤ a) (hab : a + stride x ≤ candidateStart x.t x.n) :
    Run x c S fun l c' => l = 3 ∧
      c' = { (c.write tableOffset ((i * A.cols + j : ℕ) : ℤ)).write dest
        (entry A i j hia hja).val with pc := c.pc + 3 } := by
  obtain ⟨_, hbound, hib, hcb⟩ := bounds_for_read hbase hab hia hja
  exact run_gridRead (by rw [hpc]; exact gridRead_placed hcode)
    hdest hoff hreg hir hjr hdr hi hj hc ha (gridAt_entry hg hia hja) hbase hbound hib hcb

private theorem success_jump {x : Instance} {c : Config} {S : Finset ℕ} {w : Word x.bc}
    (hpc : c.pc = eliminationAt + 138 ∨ c.pc = eliminationAt + 142)
    (hw : c.mem quotientValue = w.val) :
    Run x c S fun k d => k = 1 ∧ PreservesRecord c d ∧ ValueAt storeAt (some w) d := by
  have hfit : (storeAt : ℤ) ≤ V x := le_trans (by decide) (fixed_width x)
  have hf : listingProgram[c.pc]? = some (.jump storeAt) :=
    hpc.elim (fun h => fetch h rfl) (fun h => fetch h rfl)
  exact Wp.jump hf hfit (Wp.done ⟨rfl, ⟨rfl, rfl⟩, rfl, hw⟩)

private theorem run_value {x : Instance} {A : Grid x.t x.bc} {c : Config}
    {a i j k : ℕ} {p d : Word x.bc} (hq : ExactQuotientBlock x)
    (hpc : c.pc = eliminationAt + 118) (hia : i < A.rows) (hja : j < A.cols)
    (hka : k < A.rows) (hkb : k < A.cols)
    (hi : c.mem tableRow = i) (hj : c.mem tableColumn = j) (hk : c.mem pivotIndex = k)
    (hc : c.mem augmentedColumns = A.cols) (ha : c.mem readTable = a)
    (hp : c.mem pivot = p.val) (hd : c.mem previousPivot = d.val)
    (hpos : c.mem positiveCap = (2 : ℤ)^x.bc) (hneg : c.mem negativeCap = -(2 : ℤ)^x.bc)
    (hg : GridAt A a c) (hbase : 128 ≤ a) (hab : a + stride x ≤ candidateStart x.t x.n) :
    Run x c valueRegisters fun l c' =>
      l ≤ 21 ∧ PreservesRecord c c' ∧ ValueAt storeAt (cellValue A k p d i j) c' := by
  have hW := fixed_width x
  have hA := address_width x
  have hKeep : (Code.Elimination.keepPivotRow eliminationAt : ℤ) ≤ V x :=
    le_trans (by decide) hW
  have hZero : (Code.Elimination.zeroPivotColumn eliminationAt : ℤ) ≤ V x :=
    le_trans (by decide) hW
  obtain ⟨_, _, hib, hcb⟩ := bounds_for_read hbase hab hia hja
  have hib' : (i : ℤ) ≤ candidateStart x.t x.n := by exact_mod_cast hib
  have hjb' : (j : ℤ) ≤ candidateStart x.t x.n :=
    by exact_mod_cast hja.le.trans hcb
  have hkb' : (k : ℤ) ≤ candidateStart x.t x.n :=
    by exact_mod_cast hkb.le.trans hcb
  by_cases hik : i = k
  · refine Wp.jumpIf_pos (fetch hpc rfl) ?_ ?_ ?_
    · cond [hi, hk, hik]
    · fits [hi, hk]
    rw [show cellValue A k p d i j = some (entry A i j hia hja) by
      rw [cellValue, ite_eq_left hik, read_eq A i j hia hja]]
    refine Wp.bind (run_read_at (pc := 139) (dest := quotientValue) (S := valueRegisters)
      rfl rfl (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      hia hja hi hj hc ha hg hbase hab) ?_
    rintro _ _ ⟨rfl, rfl⟩
    refine Wp.mono (success_jump (w := entry A i j hia hja) (Or.inr rfl) ?_) ?_
    · simp [Config.write]
    rintro _ _ ⟨rfl, hsame, hvalue⟩
    exact ⟨by decide, hsame, hvalue⟩
  · refine Wp.jumpIf_neg (fetch hpc rfl) ?_ ?_ ?_
    · cond [hi, hk, hik]
    · fits [hi, hk]
    by_cases hjk : j = k
    · refine Wp.jumpIf_pos (fetch (j := 119) (by simp [hpc, Nat.add_assoc]) rfl) ?_ ?_ ?_
      · cond [hj, hk, hjk]
      · fits [hj, hk]
      refine Wp.assign (fetch (j := 143) rfl rfl) ?_ (by decide) ?_
      · fits
      refine Wp.done ⟨by decide, ⟨rfl, rfl⟩, ?_⟩
      simp [cellValue, hik, hjk, ValueAt, Config.write, Word.zero]
    · refine Wp.jumpIf_neg (fetch (j := 119) (by simp [hpc, Nat.add_assoc]) rfl) ?_ ?_ ?_
      · cond [hj, hk, hjk]
      · fits [hj, hk]
      rw [show cellValue A k p d i j =
          quotient x.bc p (entry A i j hia hja) (entry A i k hia hkb)
            (entry A k j hka hja) d by
        simp only [cellValue, hik, hjk, ite_false, updated_eq A k i j hka hkb hia hja]]
      refine Wp.bind (run_read_at (pc := 120) (dest := workX) (S := valueRegisters)
        (by simp [hpc, Nat.add_assoc]) rfl (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) hia hja hi hj hc ha hg hbase hab) ?_
      rintro _ _ ⟨rfl, rfl⟩
      have hg₁ := (hg.write_reg hbase (u := tableOffset) (v := (i * A.cols + j : ℕ))
        (by decide)).write_reg hbase (u := workX) (v := (entry A i j hia hja).val) (by decide)
      refine Wp.bind (run_read_at (pc := 123) (dest := workA) (S := valueRegisters)
        (by simp [hpc, Nat.add_assoc]) rfl (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) hia hkb
        (by simpa [Config.write] using hi) (by simpa [Config.write] using hk)
        (by simpa [Config.write] using hc) (by simpa [Config.write] using ha)
        hg₁ hbase hab) ?_
      rintro _ _ ⟨rfl, rfl⟩
      have hg₂ := (hg₁.write_reg hbase (u := tableOffset) (v := (i * A.cols + k : ℕ))
        (by decide)).write_reg hbase (u := workA) (v := (entry A i k hia hkb).val) (by decide)
      refine Wp.bind (run_read_at (pc := 126) (dest := workC) (S := valueRegisters)
        (by simp [hpc, Nat.add_assoc]) rfl (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) hka hja
        (by simpa [Config.write] using hk) (by simpa [Config.write] using hj)
        (by simpa [Config.write] using hc) (by simpa [Config.write] using ha)
        hg₂ hbase hab) ?_
      rintro _ _ ⟨rfl, rfl⟩
      refine Wp.bind (Run.widen (hq _ p (entry A i j hia hja) (entry A i k hia hkb)
        (entry A k j hka hja) d
        (by simp [hpc, Nat.add_assoc]) (by simpa [Config.write] using hp)
        (by simp [Config.write]) (by simp [Config.write]) (by simp [Config.write])
        (by simpa [Config.write] using hd)
        (by simpa [Config.write] using hpos) (by simpa [Config.write] using hneg))
        Finset.subset_union_right) ?_
      intro l c' ⟨hl, hsame, hvalue⟩
      cases h : quotient x.bc p (entry A i j hia hja) (entry A i k hia hkb)
          (entry A k j hka hja) d with
      | none =>
        exact Wp.done ⟨by omega, hsame, by simpa only [h, ValueAt] using hvalue⟩
      | some w =>
        simp only [h, ValueAt] at hvalue
        obtain ⟨hpc', hw⟩ := hvalue
        refine Wp.mono (success_jump (S := valueRegisters) (Or.inl hpc') hw) ?_
        rintro _ _ ⟨rfl, hsame', hvalue'⟩
        exact ⟨by omega, PreservesRecord.trans hsame hsame', hvalue'⟩

private structure PassState (x : Instance) (A : Grid x.t x.bc) (a b k : ℕ)
    (p d : Word x.bc) (c : Config) : Prop where
  readBase : c.mem readTable = a
  writeBase : c.mem writeTable = b
  index : c.mem pivotIndex = k
  width : c.mem augmentedColumns = A.cols
  count : c.mem tableCells = A.rows * A.cols
  pivotValue : c.mem pivot = p.val
  previous : c.mem previousPivot = d.val
  upper : c.mem positiveCap = (2 : ℤ)^x.bc
  lower : c.mem negativeCap = -(2 : ℤ)^x.bc
  grid : GridAt A a c

private def passCells (b q len : ℕ) : Finset ℕ :=
  cellRegisters ∪ Finset.Ico (b + q) (b + len)

private theorem not_cellRegister {j : ℕ} (hj : 128 ≤ j) : j ∉ cellRegisters := by
  have hs : cellRegisters ⊆ Finset.range 128 := by decide
  exact fun h => (Nat.not_lt_of_ge hj) (Finset.mem_range.mp (hs h))

private theorem PassState.kept {x : Instance} {A : Grid x.t x.bc} {a b k q : ℕ}
    {p d : Word x.bc} {c c' : Config} (h : PassState x A a b k p d c)
    (hb : Buffers x a b) (hf : ∀ j ∉ passCells b q (A.rows * A.cols), c'.mem j = c.mem j) :
    PassState x A a b k p d c' := by
  obtain ⟨ha, _, hbb, _⟩ := buffer_bounds hb
  have ha128 := (firstTableStart_ge_128 x).trans ha
  have hb128 := (firstTableStart_ge_128 x).trans hbb
  have hreg (j : ℕ) (hj : j < 128) (hn : j ∉ cellRegisters) :
      c'.mem j = c.mem j := by
    apply hf
    simp only [passCells, Finset.mem_union, Finset.mem_Ico, not_or]
    exact ⟨hn, by omega⟩
  refine ⟨(hreg _ (by decide) (by decide)).trans h.readBase,
    (hreg _ (by decide) (by decide)).trans h.writeBase,
    (hreg _ (by decide) (by decide)).trans h.index,
    (hreg _ (by decide) (by decide)).trans h.width,
    (hreg _ (by decide) (by decide)).trans h.count,
    (hreg _ (by decide) (by decide)).trans h.pivotValue,
    (hreg _ (by decide) (by decide)).trans h.previous,
    (hreg _ (by decide) (by decide)).trans h.upper,
    (hreg _ (by decide) (by decide)).trans h.lower, ?_⟩
  intro j
  rw [hf]
  · exact h.grid j
  · simp only [passCells, Finset.mem_union, Finset.mem_Ico, not_or]
    refine ⟨not_cellRegister (by omega), ?_⟩
    rintro ⟨h₁, h₂⟩
    obtain ⟨off, hOff⟩ : ∃ off, a + j.val = b + off := ⟨a + j.val - b, by omega⟩
    exact buffer_disjoint hb (j.isLt.trans_le (cells_le A)) (by
      have := cells_le A
      omega) hOff

private theorem index_bounds {x : Instance} (A : Grid x.t x.bc) {q : ℕ}
    (hq : q < A.rows * A.cols) :
    q / A.cols < A.rows ∧ q % A.cols < A.cols ∧ 0 < A.cols := by
  have hn : 0 < A.cols := by
    by_contra! h
    simp [Nat.eq_zero_of_le_zero h] at hq
  exact ⟨(Nat.div_lt_iff_lt_mul hn).mpr hq, Nat.mod_lt _ hn, hn⟩

private theorem run_indices {x : Instance} {A : Grid x.t x.bc} {c : Config}
    {S : Finset ℕ} {q : ℕ} (hpc : c.pc = cellAt)
    (hrow : tableRow ∈ S) (hcol : tableColumn ∈ S)
    (hq : q < A.rows * A.cols) (hi : c.mem tableIndex = q)
    (hc : c.mem augmentedColumns = A.cols) :
    Run x c S fun l c' => l = 2 ∧
      c' = { (c.write tableRow (q / A.cols : ℕ)).write tableColumn (q % A.cols : ℕ) with
        pc := eliminationAt + 118 } := by
  have hn := (index_bounds A hq).2.2
  have hq' := hq.trans_le (cells_le A)
  have hb : stride x ≤ candidateStart x.t x.n := by
    simp [stride, candidateStart, Nat.mul_assoc]
    omega
  have hc' : A.cols ≤ candidateStart x.t x.n := by
    have := A.colBound
    simp only [candidateStart]
    omega
  have hb' : (q : ℤ) ≤ V x := le_trans (by exact_mod_cast hq'.le.trans hb) (address_width x)
  have hc'' : (A.cols : ℤ) ≤ V x := le_trans (by exact_mod_cast hc') (address_width x)
  have hd : (↑(q / A.cols) : ℤ) ≤ V x := le_trans (by exact_mod_cast Nat.div_le_self q A.cols) hb'
  have hm : (↑(q % A.cols) : ℤ) ≤ V x :=
    le_trans (by exact_mod_cast (Nat.mod_lt q hn).le) hc''
  have hW := fixed_width x
  have hi₀ : A.cols ≠ 0 := hn.ne'
  have hd₀ : 0 ≤ (q : ℤ) / A.cols := Int.ediv_nonneg (by positivity) (by positivity)
  have hp₁ : c.pc + 1 = eliminationAt + 117 := by rw [hpc]
  have hne₁ : tableIndex ≠ tableRow := by decide
  have hne₂ : augmentedColumns ≠ tableRow := by decide
  refine Wp.compute (v := (q / A.cols : ℕ)) (fetch (j := 116) hpc rfl) ?_ ?_ hrow ?_
  · simp [ArithOp.apply, hi, hc, hi₀, Int.natCast_ediv]
  · fits [hi, hc]
  refine Wp.compute (v := (q % A.cols : ℕ))
    (fetch (j := 117) hp₁ rfl)
    ?_ ?_ hcol ?_
  · simp [ArithOp.apply, Config.write, hi, hc, hi₀, Int.natCast_emod]
  · fits [hi, hc, Config.write, hne₁, hne₂]
  exact Wp.done ⟨rfl, by simp [hpc, cellAt, Config.write, Nat.add_assoc]⟩

private theorem run_store {x : Instance} {c : Config} {b q len : ℕ}
    (hpc : c.pc = storeAt) (hb : c.mem writeTable = b) (hi : c.mem tableIndex = q)
    (hn : c.mem tableCells = len) (hq : q < len) (hbase : 128 ≤ b)
    (haddr : b + len ≤ candidateStart x.t x.n)
    (w : Word x.bc) (hw : c.mem quotientValue = w.val) :
    Run x c (passCells b q (q + 1)) fun l c' =>
      l = 3 ∧ c'.pc = (if q + 1 < len then cellAt else eliminationAt + 147) ∧
      c'.mem tableIndex = (q + 1 : ℕ) ∧ c'.mem (b + q) = w.val ∧ PreservesRecord c c' := by
  have hW := fixed_width x
  have hA := address_width x
  have hcap := cap_width x
  have ⟨hw₁, hw₂⟩ := word_range w
  have haddr' : (b : ℤ) + len ≤ candidateStart x.t x.n := by exact_mod_cast haddr
  have hq' : (q : ℤ) < len := by exact_mod_cast hq
  have hcell : (Code.Elimination.gaussJordanCell eliminationAt : ℤ) ≤ V x := le_trans (by decide) hW
  have hne₁ : tableIndex ≠ b + q := by change 71 ≠ _; omega
  have hne₂ : tableCells ≠ b + q := by change 86 ≠ _; omega
  have hne₃ : tableCells ≠ tableIndex := by decide
  refine Wp.store (a := b + q) (fetch (j := 144) hpc rfl) ?_ ?_ ?_ ?_
  · simp [hb, hi, Nat.cast_add]
  · fits [hb, hi, hw, zero_add, Nat.cast_add]
  · simp [passCells]
  refine Wp.compute (v := (q + 1 : ℕ))
    (fetch (j := 145) (by simp [hpc, storeAt, Nat.add_assoc]) rfl) ?_ ?_ ?_ ?_
  · simp [ArithOp.apply, Config.write, hi, hne₁]
  · fits [Config.write, hi, hne₁, Nat.cast_add]
  · exact Finset.mem_union_left _ (by decide)
  by_cases h : q + 1 < len
  · have h' : ((q + 1 : ℕ) : ℤ) < len := by exact_mod_cast h
    refine Wp.jumpIf_pos (fetch (j := 146) (by simp [hpc, storeAt, Nat.add_assoc]) rfl) ?_ ?_ ?_
    · cond [Config.write, hn, hne₂, hne₃]
    · fits [Config.write, hn, hne₂, hne₃]
    refine Wp.done ⟨rfl, ?_, ?_, ?_, ⟨rfl, rfl⟩⟩
    · exact (ite_eq_left h).symm
    · simp [Config.write]
    · simp [Config.write, Ne.symm hne₁, hw]
  · have h' : ¬ ((q + 1 : ℕ) : ℤ) < len := by exact_mod_cast h
    refine Wp.jumpIf_neg (fetch (j := 146) (by simp [hpc, storeAt, Nat.add_assoc]) rfl) ?_ ?_ ?_
    · cond [Config.write, hn, hne₂, hne₃]
    · fits [Config.write, hn, hne₂, hne₃]
    refine Wp.done ⟨rfl, ?_, ?_, ?_, ⟨rfl, rfl⟩⟩
    · simp [hpc, storeAt, Nat.add_assoc, h]
    · simp [Config.write]
    · simp [Config.write, Ne.symm hne₁, hw]

private theorem pass_sub {b q q' len len' : ℕ} (h₁ : q ≤ q') (h₂ : len' ≤ len) :
    passCells b q' len' ⊆ passCells b q len := by
  intro j
  simp only [passCells, Finset.mem_union, Finset.mem_Ico]
  rintro (h | ⟨h, h'⟩)
  · exact Or.inl h
  · exact Or.inr ⟨by omega, by omega⟩

private theorem run_cell {x : Instance} {A : Grid x.t x.bc} {c : Config}
    {a b k q : ℕ} {p d : Word x.bc} (hx : ExactQuotientBlock x)
    (hb : Buffers x a b) (h : PassState x A a b k p d c)
    (hpc : c.pc = cellAt) (hindex : c.mem tableIndex = q)
    (hk₁ : k < A.rows) (hk₂ : k < A.cols) (hq : q < A.rows * A.cols) :
    Run x c (passCells b q (q + 1)) fun l c' => l ≤ 26 ∧ PreservesRecord c c' ∧
      match cellValue A k p d (q / A.cols) (q % A.cols) with
      | none => c'.pc = eliminationRejectAt
      | some w =>
        c'.pc = (if q + 1 < A.rows * A.cols then cellAt else eliminationAt + 147) ∧
        c'.mem tableIndex = (q + 1 : ℕ) ∧ c'.mem (b + q) = w.val := by
  obtain ⟨ha, ha', hb₀, hb'⟩ := buffer_bounds hb
  have ha128 := (firstTableStart_ge_128 x).trans ha
  have hb128 := (firstTableStart_ge_128 x).trans hb₀
  obtain ⟨hi, hj, _⟩ := index_bounds A hq
  have hkeep (j : ℕ) (hj : j ≠ tableRow) (hk : j ≠ tableColumn) :
      ((c.write tableRow (q / A.cols : ℕ)).write tableColumn (q % A.cols : ℕ)).mem j = c.mem j :=
    by simp [Config.write, hj, hk]
  refine Wp.bind (run_indices (S := passCells b q (q + 1)) hpc (by simp [passCells, cellRegisters])
    (by simp [passCells, cellRegisters]) hq hindex h.width) ?_
  rintro _ _ ⟨rfl, rfl⟩
  have hg := (h.grid.write_reg ha128 (u := tableRow) (v := (q / A.cols : ℕ))
    (by decide)).write_reg ha128 (u := tableColumn) (v := (q % A.cols : ℕ)) (by decide)
  have hr := run_value (c := { (c.write tableRow (q / A.cols : ℕ)).write tableColumn
      (q % A.cols : ℕ) with pc := eliminationAt + 118 }) hx rfl hi hj hk₁ hk₂
    (by simp [Config.write]) (by simp [Config.write])
    ((hkeep _ (by decide) (by decide)).trans h.index)
    ((hkeep _ (by decide) (by decide)).trans h.width)
    ((hkeep _ (by decide) (by decide)).trans h.readBase)
    ((hkeep _ (by decide) (by decide)).trans h.pivotValue)
    ((hkeep _ (by decide) (by decide)).trans h.previous)
    ((hkeep _ (by decide) (by decide)).trans h.upper)
    ((hkeep _ (by decide) (by decide)).trans h.lower) hg ha128 ha'
  have hsubset : valueRegisters ⊆ passCells b q (q + 1) :=
    Finset.subset_union_right.trans Finset.subset_union_left
  refine Wp.bind (Run.widen (Run.kept hr) hsubset) ?_
  intro l c' ⟨⟨hl, hsame, hv⟩, hf⟩
  cases hw : cellValue A k p d (q / A.cols) (q % A.cols) with
  | none => exact Wp.done ⟨by omega, hsame, by simpa only [hw, ValueAt] using hv⟩
  | some w =>
    simp only [hw, ValueAt] at hv
    obtain ⟨hpc', hv⟩ := hv
    have hb'': b + A.rows * A.cols ≤ candidateStart x.t x.n := by
      have := cells_le A
      omega
    refine Wp.mono (run_store hpc'
      ((hf _ (by decide)).trans ((hkeep _ (by decide) (by decide)).trans h.writeBase))
      ((hf _ (by decide)).trans ((hkeep _ (by decide) (by decide)).trans hindex))
      ((hf _ (by decide)).trans ((hkeep _ (by decide) (by decide)).trans h.count))
      hq hb128 hb'' w hv) ?_
    rintro _ _ ⟨rfl, hpc'', hindex', hmem, hsame'⟩
    exact ⟨by omega, PreservesRecord.trans hsame hsame', hpc'', hindex', hmem⟩

private abbrev flatValue {x : Instance} (A : Grid x.t x.bc) (k : ℕ)
    (p d : Word x.bc) (q : ℕ) : Option (Word x.bc) :=
  cellValue A k p d (q / A.cols) (q % A.cols)

private def GridExit {x : Instance} (A : Grid x.t x.bc) (b k q : ℕ) (p d : Word x.bc)
    (c : Config) : Prop :=
  (c.pc = eliminationRejectAt ∧ ∃ j : Fin (A.rows * A.cols), flatValue A k p d j = none) ∨
  (c.pc = eliminationAt + 147 ∧ ∀ j : Fin (A.rows * A.cols), q ≤ j.val →
    ∃ w, flatValue A k p d j = some w ∧ c.mem (b + j.val) = w.val)

private theorem run_pass {x : Instance} {A : Grid x.t x.bc} {a b k : ℕ}
    {p d : Word x.bc} (hx : ExactQuotientBlock x) (hb : Buffers x a b)
    (hk₁ : k < A.rows) (hk₂ : k < A.cols) (fuel : ℕ) :
    ∀ (q : ℕ) (c : Config), q < A.rows * A.cols → q + fuel = A.rows * A.cols →
      PassState x A a b k p d c → c.pc = cellAt → c.mem tableIndex = q →
      Run x c (passCells b q (A.rows * A.cols)) fun l c' =>
        l ≤ 26 * fuel ∧ PreservesRecord c c' ∧ GridExit A b k q p d c' := by
  induction fuel with
  | zero =>
    intro q c hq he
    omega
  | succ fuel ih =>
    intro q c hq he h hpc hqreg
    have hs : passCells b q (q + 1) ⊆ passCells b q (A.rows * A.cols) :=
      pass_sub le_rfl (by omega)
    refine Wp.bind (Run.widen (Run.kept (run_cell hx hb h hpc hqreg hk₁ hk₂ hq)) hs) ?_
    intro l c' ⟨⟨hl, hsame, hout⟩, hf⟩
    cases hv : flatValue A k p d q with
    | none =>
      simp only [flatValue] at hv
      simp only [hv] at hout
      exact Wp.done ⟨by omega, hsame, Or.inl ⟨hout, ⟨⟨q, hq⟩, hv⟩⟩⟩
    | some w =>
      simp only [flatValue] at hv
      simp only [hv] at hout
      obtain ⟨hpc', hindex, hword⟩ := hout
      by_cases hnext : q + 1 < A.rows * A.cols
      · have hpc'' : c'.pc = cellAt := hpc'.trans (ite_eq_left hnext)
        have hstate := h.kept hb fun j hj => hf j fun hmem => hj (hs hmem)
        have hs' : passCells b (q + 1) (A.rows * A.cols) ⊆
            passCells b q (A.rows * A.cols) := pass_sub (by omega) le_rfl
        refine Wp.mono (Run.widen (Run.kept (ih _ _ hnext (by omega) hstate hpc'' hindex)) hs') ?_
        intro l' c'' ⟨⟨hl', hsame', hout'⟩, hf'⟩
        refine ⟨by omega, PreservesRecord.trans hsame hsame', ?_⟩
        rcases hout' with hbad | ⟨hstop, hwrites⟩
        · exact Or.inl hbad
        · refine Or.inr ⟨hstop, fun j hj => ?_⟩
          by_cases hj' : j.val = q
          · refine ⟨w, by simpa only [flatValue, hj'] using hv, ?_⟩
            rw [hj', hf', hword]
            simp only [passCells, Finset.mem_union, Finset.mem_Ico, not_or]
            refine ⟨not_cellRegister ?_, by omega⟩
            obtain ⟨_, _, hx', _⟩ := buffer_bounds hb
            have := (firstTableStart_ge_128 x).trans hx'
            omega
          · exact hwrites j (by omega)
      · refine Wp.done ⟨by omega, hsame, Or.inr ⟨?_, ?_⟩⟩
        · simpa [hnext] using hpc'
        · intro j hj
          have hj' : j.val = q := by have := j.isLt; omega
          exact ⟨w, by simpa only [flatValue, hj'] using hv, by simpa only [hj'] using hword⟩

private theorem grid_result {x : Instance} {A : Grid x.t x.bc} {b k : ℕ}
    {p d : Word x.bc} {c : Config} (h : GridExit A b k 0 p d c) :
    match EliminationOption.grid (m := x.t) A.rows A.cols (cellValue A k p d) with
    | none => c.pc = eliminationRejectAt
    | some Y => c.pc = eliminationAt + 147 ∧ Y.rows = A.rows ∧ Y.cols = A.cols ∧
        GridAt Y b c := by
  unfold EliminationOption.grid
  rw [dite_eq_left ⟨A.rowBound, A.colBound⟩]
  let f : Fin (A.rows * A.cols) → Option (Word x.bc) := fun i => flatValue A k p d i
  change match
      (Vector.ofFnM f).bind (fun v => some ⟨A.rows, A.cols, A.rowBound, A.colBound, v⟩) with
    | none => c.pc = eliminationRejectAt
    | some Y => c.pc = eliminationAt + 147 ∧ Y.rows = A.rows ∧ Y.cols = A.cols ∧
        GridAt Y b c
  rcases h with ⟨hpc, j, hnone⟩ | ⟨hpc, hmem⟩
  · cases hv : Vector.ofFnM f with
    | none => exact hpc
    | some v =>
      have hv' := (EliminationOption.ofFnM_some_iff f v).mp hv j
      have hn : f j = none := hnone
      rw [hn] at hv'
      cases hv'
  · let v : Vector (Word x.bc) (A.rows * A.cols) :=
      Vector.ofFn fun j => (f j).get (by
        obtain ⟨w, hw, _⟩ := hmem j (Nat.zero_le _)
        simp [show f j = some w from hw])
    have hv : ∀ j, f j = some (v.get j) := by
      intro j
      obtain ⟨w, hw, _⟩ := hmem j (Nat.zero_le _)
      change f j = some w at hw
      change f j = some v[j.val]
      simp only [v, Vector.getElem_ofFn]
      exact (Option.some_get _).symm
    rw [(EliminationOption.ofFnM_some_iff f v).mpr hv]
    refine ⟨hpc, rfl, rfl, ?_⟩
    intro j
    obtain ⟨w, hw, hval⟩ := hmem j (Nat.zero_le _)
    rw [hval]
    exact congrArg Subtype.val (Option.some.inj (hw.symm.trans (hv j)))

private def pivotRegisters : Finset ℕ :=
  cellRegisters ∪ {pivot, pivotIndex, previousPivot, readTable, writeTable}

private def phaseCells (x : Instance) : Finset ℕ :=
  pivotRegisters ∪ Finset.Ico (firstTableStart x) (secondTableStart x + stride x)

private theorem pass_subset {x : Instance} {a b q len : ℕ} (hb : Buffers x a b)
    (hlen : len ≤ stride x) : passCells b q len ⊆ phaseCells x := by
  intro j hj
  simp only [passCells, phaseCells, Finset.mem_union, Finset.mem_Ico] at hj ⊢
  rcases hj with h | ⟨h₁, h₂⟩
  · exact Or.inl (Finset.mem_union_left _ h)
  · refine Or.inr ?_
    rcases hb with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp only [secondTableStart] at h₁ h₂ ⊢ <;> omega

private structure PivotState (x : Instance) (r : ℕ) (A : Grid x.t x.bc) (d : Word x.bc)
    (c : Config) : Prop where
  buffers : ∃ a b, Buffers x a b ∧ c.mem readTable = a ∧ c.mem writeTable = b ∧ GridAt A a c
  rankValue : c.mem rank = r
  width : c.mem augmentedColumns = A.cols
  count : c.mem tableCells = A.rows * A.cols
  previous : c.mem previousPivot = d.val
  upper : c.mem positiveCap = (2 : ℤ)^x.bc
  lower : c.mem negativeCap = -(2 : ℤ)^x.bc

private def pivotPrepRegisters : Finset ℕ := {tableOffset, pivot, tableIndex}

private theorem prep_subset : pivotPrepRegisters ⊆ pivotRegisters := by decide

private theorem run_pivot_prep {x : Instance} {r a b : ℕ} {A : Grid x.t x.bc} {d : Word x.bc}
    {c : Config} (k : Fin r) (hpc : c.pc = stepAt) (hk : c.mem pivotIndex = k.val)
    (hka : k.val < A.rows) (hkb : k.val < A.cols)
    (hb : Buffers x a b) (ha : c.mem readTable = a) (hb' : c.mem writeTable = b)
    (hg : GridAt A a c) (hs : PivotState x r A d c) :
    let p := entry A k.val k.val hka hkb
    Run x c pivotPrepRegisters fun l c' => l ≤ 5 ∧ PreservesRecord c c' ∧
      if 0 < p.val then
        c'.pc = cellAt ∧ c'.mem tableIndex = 0 ∧ PassState x A a b k.val p d c'
      else c'.pc = eliminationRejectAt := by
  dsimp only
  obtain ⟨hlo, hhi, _, _⟩ := buffer_bounds hb
  have ha128 := (firstTableStart_ge_128 x).trans hlo
  have hW := fixed_width x
  have hC := cap_width x
  have hr : (Code.Elimination.rejected eliminationAt : ℤ) ≤ V x := le_trans (by decide) hW
  obtain ⟨hp₁, hp₂⟩ := word_range (entry A k.val k.val hka hkb)
  refine Wp.bind (run_read_at (pc := 111) (dest := pivot) (S := pivotPrepRegisters)
    hpc rfl (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    hka hkb hk hk hs.width ha hg ha128 hhi) ?_
  rintro _ _ ⟨rfl, rfl⟩
  by_cases hpos : 0 < (entry A k.val k.val hka hkb).val
  · refine Wp.jumpIf_neg (fetch (j := 114) (by rw [hpc]) rfl) ?_ ?_ ?_
    · cond [Config.write]
    · fits [Config.write]
    refine Wp.assign (fetch (j := 115) (by simp [hpc, Nat.add_assoc]) rfl) ?_ (by decide) ?_
    · fits
    refine Wp.done ⟨by decide, ⟨rfl, rfl⟩, ?_⟩
    simp only [hpos, ite_true]
    refine ⟨?_, ?_, ?_⟩
    · simp [hpc, Nat.add_assoc]
    · simp [Config.write]
    · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simpa [Config.write] using ha
      · simpa [Config.write] using hb'
      · simpa [Config.write] using hk
      · simpa [Config.write] using hs.width
      · simpa [Config.write] using hs.count
      · simp [Config.write]
      · simpa [Config.write] using hs.previous
      · simpa [Config.write] using hs.upper
      · simpa [Config.write] using hs.lower
      · exact ((hg.write_reg ha128 (u := tableOffset) (by decide)).write_reg ha128
          (u := pivot) (by decide)).write_reg ha128 (u := tableIndex) (by decide)
  · refine Wp.jumpIf_pos (fetch (j := 114) (by rw [hpc]) rfl) ?_ ?_ ?_
    · cond [Config.write]
    · fits [Config.write]
    exact Wp.done ⟨by decide, ⟨rfl, rfl⟩, by simp [hpos]⟩

private def swapRegisters : Finset ℕ := {workX, readTable, writeTable, previousPivot, pivotIndex}

private theorem swap_subset : swapRegisters ⊆ pivotRegisters := by decide

private theorem run_swap {x : Instance} {r a b : ℕ} {c : Config} {p : Word x.bc}
    (k : Fin r) (hr : r ≤ x.t) (hb : Buffers x a b)
    (hpc : c.pc = eliminationAt + 147)
    (hread : c.mem readTable = a) (hwrite : c.mem writeTable = b) (hval : c.mem pivot = p.val)
    (hindex : c.mem pivotIndex = k.val) (hrank : c.mem rank = r) :
    Run x c swapRegisters fun l c' => l = 6 ∧ PreservesRecord c c' ∧
      c'.pc = (if k.val + 1 < r then stepAt else coefficientAt) ∧
      c'.mem readTable = b ∧ c'.mem writeTable = a ∧
      c'.mem previousPivot = p.val ∧ c'.mem pivotIndex = (k.val + 1 : ℕ) := by
  obtain ⟨_, ha, _, hb'⟩ := buffer_bounds hb
  have hW := fixed_width x
  have hA := address_width x
  have hC := cap_width x
  have hstep : (Code.Elimination.gaussJordanStep eliminationAt : ℤ) ≤ V x := le_trans (by decide) hW
  have ha' : (a : ℤ) ≤ candidateStart x.t x.n := by exact_mod_cast (show a ≤ _ by omega)
  have hb'' : (b : ℤ) ≤ candidateStart x.t x.n := by exact_mod_cast (show b ≤ _ by omega)
  have hz : x.t ≤ candidateStart x.t x.n := by simp [candidateStart]; omega
  have hr' : (r : ℤ) ≤ candidateStart x.t x.n := by exact_mod_cast hr.trans hz
  have hk' : (k.val : ℤ) < r := by exact_mod_cast k.isLt
  obtain ⟨hp₁, hp₂⟩ := word_range p
  refine Wp.assign (fetch (j := 147) hpc rfl) ?_ (by decide) ?_
  · fits [hread]
  refine Wp.assign (fetch (j := 148) (by simp [hpc, Nat.add_assoc]) rfl) ?_ (by decide) ?_
  · simpa [Config.write, hwrite] using (show InRange (V x) [75, 76, (b : ℤ)] by fits)
  refine Wp.assign (fetch (j := 149) (by simp [hpc, Nat.add_assoc]) rfl) ?_ (by decide) ?_
  · simpa [Config.write, hread] using (show InRange (V x) [76, 56, (a : ℤ)] by fits)
  refine Wp.assign (fetch (j := 150) (by simp [hpc, Nat.add_assoc]) rfl) ?_ (by decide) ?_
  · simpa [Config.write, hval] using (show InRange (V x) [77, 80, p.val] by fits)
  refine Wp.compute (v := (k.val + 1 : ℕ))
    (fetch (j := 151) (by simp [hpc, Nat.add_assoc]) rfl) ?_ ?_ (by decide) ?_
  · simp [Config.write, ArithOp.apply, hindex]
  · simpa [Config.write, hindex] using
      (show InRange (V x) [61, 61, k.val, 1, (k.val + 1 : ℕ)] by fits)
  by_cases h : k.val + 1 < r
  · have h' : ((k.val + 1 : ℕ) : ℤ) < r := by exact_mod_cast h
    refine Wp.jumpIf_pos (fetch (j := 152) (by simp [hpc, Nat.add_assoc]) rfl) ?_ ?_ ?_
    · simpa [Config.write, Comparison.holds, hrank] using h'
    · simpa [Config.write, hrank] using
        (show InRange (V x) [61, (k.val + 1 : ℕ), 78, r,
          (Code.Elimination.gaussJordanStep eliminationAt : ℕ)] by fits)
    refine Wp.done ⟨rfl, ⟨rfl, rfl⟩, ?_, ?_, ?_, ?_, ?_⟩
    all_goals simp [Config.write, h, hread, hwrite, hval]
  · have h' : ¬ ((k.val + 1 : ℕ) : ℤ) < r := by exact_mod_cast h
    refine Wp.jumpIf_neg (fetch (j := 152) (by simp [hpc, Nat.add_assoc]) rfl) ?_ ?_ ?_
    · simpa [Config.write, Comparison.holds, hrank] using h'
    · simpa [Config.write, hrank] using
        (show InRange (V x) [61, (k.val + 1 : ℕ), 78, r,
          (Code.Elimination.gaussJordanStep eliminationAt : ℕ)] by fits)
    refine Wp.done ⟨rfl, ⟨rfl, rfl⟩, ?_, ?_, ?_, ?_, ?_⟩
    all_goals simp [Config.write, h, hread, hwrite, hval, hpc, Nat.add_assoc]

private theorem step_eq {x : Instance} {r : ℕ} {A : Grid x.t x.bc} {d : Word x.bc}
    (k : Fin r) (hrows : A.rows = r) (hcols : A.cols = r + x.t)
    (hk₁ : k.val < A.rows) (hk₂ : k.val < A.cols) :
    EliminationOption.gaussJordanStep r (A, d) k =
      let p := entry A k.val k.val hk₁ hk₂
      if 0 < p.val then
        (EliminationOption.grid (m := x.t) A.rows A.cols (cellValue A k.val p d)).map
          (fun Y => (Y, p))
      else none := by
  simp only [EliminationOption.gaussJordanStep, read_eq A k.val k.val hk₁ hk₂, bind,
    Option.bind_some]
  congr 1
  change ((EliminationOption.grid (m := x.t) r (r + x.t)
      (cellValue A k.val (entry A k.val k.val hk₁ hk₂) d)).bind (fun Y => some (Y, _))) = _
  rw [congrArg₂ (fun a b => EliminationOption.grid (m := x.t) a b
    (cellValue A k.val (entry A k.val k.val hk₁ hk₂) d)) hrows.symm hcols.symm]
  cases EliminationOption.grid (m := x.t) A.rows A.cols
    (cellValue A k.val (entry A k.val k.val hk₁ hk₂) d) <;> rfl

private def PivotExit {x : Instance} (r k : ℕ) (z : Option (Grid x.t x.bc × Word x.bc))
    (c : Config) : Prop :=
  match z with
  | none => c.pc = eliminationRejectAt
  | some (A, d) =>
      c.pc = (if k < r then stepAt else coefficientAt) ∧
      c.mem pivotIndex = k ∧ A.rows = r ∧ A.cols = r + x.t ∧ PivotState x r A d c

private theorem run_pivot {x : Instance} {r : ℕ} {A : Grid x.t x.bc} {d : Word x.bc}
    {c : Config} (hq : ExactQuotientBlock x) (k : Fin r)
    (hrows : A.rows = r) (hcols : A.cols = r + x.t)
    (hc : c.pc = stepAt) (hindex : c.mem pivotIndex = k.val) (hs : PivotState x r A d c) :
    Run x c (phaseCells x) fun l c' => l ≤ 11 + 26 * (A.rows * A.cols) ∧
      PreservesRecord c c' ∧
      PivotExit r (k.val + 1) (EliminationOption.gaussJordanStep r (A, d) k) c' := by
  obtain ⟨a, b, hb, ha, hb', hg⟩ := hs.buffers
  have hk₁ : k.val < A.rows := hrows ▸ k.isLt
  have hk₂ : k.val < A.cols := by rw [hcols]; exact k.isLt.trans_le (Nat.le_add_right _ _)
  have hsp : pivotPrepRegisters ⊆ phaseCells x := prep_subset.trans Finset.subset_union_left
  rw [step_eq k hrows hcols hk₁ hk₂]
  refine Wp.bind (Run.widen (Run.kept (run_pivot_prep k hc hindex hk₁ hk₂ hb ha hb' hg hs)) hsp) ?_
  intro l c' ⟨⟨hl, hsame, hpost⟩, hf⟩
  by_cases hpos : 0 < (entry A k.val k.val hk₁ hk₂).val
  · rw [ite_eq_left hpos] at hpost ⊢
    obtain ⟨hpc, hcell, hstate⟩ := hpost
    have hlen : 0 < A.rows * A.cols := Nat.mul_pos (by omega) (by omega)
    have hpass := run_pass hq hb hk₁ hk₂ (A.rows * A.cols) 0 c' hlen (Nat.zero_add _)
      hstate hpc hcell
    refine Wp.bind (Run.widen (Run.kept hpass) (pass_subset hb (cells_le A))) ?_
    intro l' c'' ⟨⟨hl', hsame', hpass⟩, hkeep⟩
    have hrank' : c''.mem rank = r := by
      rw [hkeep, hf]
      · exact hs.rankValue
      · decide
      · obtain ⟨_, _, hbb, _⟩ := buffer_bounds hb
        have h128 := (firstTableStart_ge_128 x).trans hbb
        simp only [passCells, Nat.add_zero, Finset.mem_union, Finset.mem_Ico, not_or]
        exact ⟨by decide, by change ¬ (b ≤ 78 ∧ _); omega⟩
    have hstate' := hstate.kept hb hkeep
    have hout := grid_result hpass
    cases hY : EliminationOption.grid (m := x.t) A.rows A.cols
        (cellValue A k.val (entry A k.val k.val hk₁ hk₂) d) with
    | none =>
      simp only [hY] at hout
      exact Wp.done ⟨by omega, PreservesRecord.trans hsame hsame', hout⟩
    | some Y =>
      simp only [hY] at hout
      obtain ⟨hpc', hyR, hyC, hy⟩ := hout
      have hs' : swapRegisters ⊆ phaseCells x := swap_subset.trans Finset.subset_union_left
      refine Wp.mono (Run.widen (Run.kept (run_swap k (hrows ▸ A.rowBound) hb hpc'
        hstate'.readBase hstate'.writeBase hstate'.pivotValue hstate'.index hrank')) hs') ?_
      rintro _ c₃ ⟨⟨rfl, hsame'', hpc₃, hr₃, hw₃, hd₃, hk₃⟩, hf₃⟩
      refine ⟨by omega, PreservesRecord.trans (PreservesRecord.trans hsame hsame') hsame'',
        hpc₃, hk₃, hyR.trans hrows, hyC.trans hcols, ?_⟩
      refine ⟨⟨b, a, hb.swap, hr₃, hw₃, ?_⟩, (hf₃ _ (by decide)).trans hrank', ?_, ?_,
        hd₃, (hf₃ _ (by decide)).trans hstate'.upper, (hf₃ _ (by decide)).trans hstate'.lower⟩
      · intro j
        rw [hf₃ _ ?_, hy j]
        have h128 : 128 ≤ b := (firstTableStart_ge_128 x).trans (buffer_bounds hb).2.2.1
        have hs128 : swapRegisters ⊆ Finset.range 128 := by decide
        exact fun hmem => (Nat.not_lt_of_ge (show 128 ≤ b + j.val by omega))
          (Finset.mem_range.mp (hs128 hmem))
      · rw [hf₃ _ (by decide), hstate'.width, hyC]
      · rw [hf₃ _ (by decide), hstate'.count, hyR, hyC]
  · simp only [hpos, ite_false] at hpost ⊢
    exact Wp.done ⟨by omega, hsame, hpost⟩

private abbrev pivotSteps (x : Instance) := 11 + 26 * stride x

private theorem run_pivots {x : Instance} {r : ℕ} (hq : ExactQuotientBlock x) (fuel : ℕ) :
    ∀ (j : ℕ) (A : Grid x.t x.bc) (d : Word x.bc) (c : Config),
      j + fuel = r → A.rows = r → A.cols = r + x.t →
      PivotState x r A d c → c.mem pivotIndex = j →
      c.pc = (if j < r then stepAt else coefficientAt) →
      Run x c (phaseCells x) fun l c' => l ≤ pivotSteps x * fuel ∧ PreservesRecord c c' ∧
        PivotExit r r (((List.finRange r).drop j).foldlM (EliminationOption.gaussJordanStep r)
          (A, d)) c' := by
  induction fuel with
  | zero =>
    intro j A d c hj hA hC hs hi hc
    have hj' : j = r := by omega
    subst j
    have hl : (List.finRange r).drop r = [] := List.drop_eq_nil_iff.mpr (by simp)
    rw [hl]
    exact Wp.done ⟨by simp, ⟨rfl, rfl⟩, hc, hi, hA, hC, hs⟩
  | succ fuel ih =>
    intro j A d c hj hA hC hs hi hc
    have hj' : j < r := by omega
    have hj'' : j < (List.finRange r).length := by simpa using hj'
    rw [List.drop_eq_getElem_cons hj'', List.getElem_finRange, List.foldlM_cons]
    change Run x c (phaseCells x) fun l c' => l ≤ pivotSteps x * (fuel + 1) ∧
      PreservesRecord c c' ∧
      PivotExit r r ((EliminationOption.gaussJordanStep r (A, d) ⟨j, hj'⟩).bind
        (fun s => ((List.finRange r).drop (j + 1)).foldlM
          (EliminationOption.gaussJordanStep r) s)) c'
    refine Wp.bind (run_pivot hq ⟨j, hj'⟩ hA hC (hc.trans (ite_eq_left hj')) hi hs) ?_
    intro l c' ⟨hl, hsame, hpost⟩
    have hcost : l ≤ pivotSteps x := by
      exact hl.trans (Nat.add_le_add_left (Nat.mul_le_mul_left 26 (cells_le A)) 11)
    cases hstep : EliminationOption.gaussJordanStep r (A, d) ⟨j, hj'⟩ with
    | none =>
      simp only [hstep, PivotExit] at hpost
      simp only [Option.bind_none]
      exact Wp.done ⟨by rw [Nat.mul_succ]; omega, hsame, hpost⟩
    | some ad =>
      obtain ⟨Y, d'⟩ := ad
      simp only [hstep, PivotExit] at hpost
      obtain ⟨hpc, hk, hrows, hcols, hstate⟩ := hpost
      simp only [Option.bind_some]
      refine Wp.mono (ih (j + 1) Y d' c' (by omega) hrows hcols hstate hk hpc) ?_
      intro l' c'' ⟨hl', hsame', hout⟩
      exact ⟨by rw [Nat.mul_succ]; omega, PreservesRecord.trans hsame hsame', hout⟩

private def startRegisters : Finset ℕ := {previousPivot, pivotIndex}

private theorem start_subset : startRegisters ⊆ pivotRegisters := by decide

private theorem run_start {x : Instance} {c : Config} {r : ℕ} (hr : r ≤ x.t)
    (hpc : c.pc = startAt) (hRank : c.mem rank = r) :
    Run x c startRegisters fun l c' => l = 3 ∧ PreservesRecord c c' ∧
      c'.pc = (if 0 < r then stepAt else coefficientAt) ∧
      c'.mem pivotIndex = 0 ∧ c'.mem previousPivot = (Word.one x.bc).val := by
  have hW := fixed_width x
  have hN : x.t ≤ candidateStart x.t x.n := by simp [candidateStart]; omega
  have hR : (r : ℤ) ≤ candidateStart x.t x.n := by exact_mod_cast hr.trans hN
  have hA := address_width x
  have hdst : (Code.Elimination.startCoefficients eliminationAt : ℤ) ≤ V x :=
    le_trans (by decide) hW
  refine Wp.assign (fetch (j := 108) hpc rfl) ?_ (by decide) ?_
  · fits
  refine Wp.assign (fetch (j := 109) (by rw [hpc]) rfl) ?_ (by decide) ?_
  · fits
  rcases r with _ | r
  · refine Wp.jumpIf_pos (fetch (j := 110) (by simp [hpc, Nat.add_assoc]) rfl) ?_ ?_ ?_
    · simp [Config.write, Comparison.holds, hRank]
    · simpa [Config.write, hRank] using
        (show InRange (V x) [61, 0, 78, 0,
          (Code.Elimination.startCoefficients eliminationAt : ℕ)] by fits)
    exact Wp.done ⟨rfl, ⟨rfl, rfl⟩, rfl, rfl, rfl⟩
  · refine Wp.jumpIf_neg (fetch (j := 110) (by simp [hpc, Nat.add_assoc]) rfl) ?_ ?_ ?_
    · simp [Config.write, Comparison.holds, hRank]; omega
    · simpa [Config.write, hRank] using
        (show InRange (V x) [61, 0, 78, (r + 1 : ℕ),
          (Code.Elimination.startCoefficients eliminationAt : ℕ)] by fits)
    refine Wp.done ⟨rfl, ⟨rfl, rfl⟩, ?_, rfl, rfl⟩
    simp [hpc, Nat.add_assoc]

private theorem buffers_from_state {x : Instance} {c : Config} {A : Grid x.t x.bc}
    (hs : EliminationState x c) (hA : HoldsGrid x A c) :
    ∃ a b, Buffers x a b ∧ c.mem readTable = a ∧ c.mem writeTable = b ∧ GridAt A a c := by
  obtain ⟨ht, hm⟩ := hA
  have h₀ : c.mem firstTableBase = firstTableStart x := hs.2.2.2.2.2.2.2.1
  have h₁ : c.mem secondTableBase = secondTableStart x := hs.2.2.2.2.2.2.2.2.1
  rcases ht with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · refine ⟨firstTableStart x, secondTableStart x, Or.inl ⟨rfl, rfl⟩, ha.trans h₀, hb.trans h₁, ?_⟩
    simpa only [GridAt, ha, h₀, Int.toNat_natCast] using hm
  · refine ⟨secondTableStart x, firstTableStart x, Or.inr ⟨rfl, rfl⟩, ha.trans h₁, hb.trans h₀, ?_⟩
    simpa only [GridAt, ha, h₁, Int.toNat_natCast] using hm

private def PhaseExit {x : Instance} (r : ℕ) (z : Option (Grid x.t x.bc × Word x.bc))
    (c : Config) : Prop :=
  match z with
  | none => c.pc = fullSetupAt
  | some (Y, d) => c.pc = coefficientAt ∧ Y.rows = r ∧ Y.cols = r + x.t ∧ PivotState x r Y d c

private theorem run_phase {x : Instance} {c : Config} {r : ℕ} {A : Grid x.t x.bc}
    (hq : ExactQuotientBlock x) (hc : c.pc = startAt) (hs : EliminationState x c)
    (hr : r ≤ x.t) (hRank : c.mem rank = r) (hA : HoldsGrid x A c)
    (hrows : A.rows = r) (hcols : A.cols = r + x.t)
    (hwidth : c.mem augmentedColumns = A.cols) (hlen : c.mem tableCells = A.rows * A.cols) :
    Run x c (phaseCells x) fun l c' => l ≤ 4 + pivotSteps x * r ∧ PreservesRecord c c' ∧
      PhaseExit r (EliminationOption.gaussJordan r A) c' := by
  have hStart : startRegisters ⊆ phaseCells x := start_subset.trans Finset.subset_union_left
  refine Wp.bind (Run.widen (Run.kept (run_start hr hc hRank)) hStart) ?_
  rintro _ c' ⟨⟨rfl, hsame, hpc, hindex, hprev⟩, hf⟩
  have hin : PivotState x r A (Word.one x.bc) c' := by
    obtain ⟨a, b, hb, ha, hb', hg⟩ := buffers_from_state hs hA
    refine ⟨⟨a, b, hb, (hf _ (by decide)).trans ha, (hf _ (by decide)).trans hb', ?_⟩,
      (hf _ (by decide)).trans hRank, (hf _ (by decide)).trans hwidth,
      (hf _ (by decide)).trans hlen, hprev,
      (hf _ (by decide)).trans hs.2.2.2.1, (hf _ (by decide)).trans hs.2.2.2.2.1⟩
    intro j
    rw [hf _ ?_, hg j]
    have h128 := (firstTableStart_ge_128 x).trans (buffer_bounds hb).1
    have hs128 : startRegisters ⊆ Finset.range 128 := by decide
    exact fun hm => (Nat.not_lt_of_ge (show 128 ≤ a + j.val by omega))
      (Finset.mem_range.mp (hs128 hm))
  have hloop := run_pivots hq r 0 A (Word.one x.bc) c' (Nat.zero_add _) hrows hcols hin hindex hpc
  simp only [List.drop_zero] at hloop
  change Run x c' (phaseCells x) (fun l c'' => l ≤ pivotSteps x * r ∧ PreservesRecord c' c'' ∧
    PivotExit r r (EliminationOption.gaussJordan r A) c'') at hloop
  refine Wp.bind hloop ?_
  intro l c'' ⟨hl, hsame', hout⟩
  cases ho : EliminationOption.gaussJordan r A with
  | none =>
    simp only [ho, PivotExit] at hout
    have hW : (fullSetupAt : ℤ) ≤ V x := le_trans (by rw [fullSetupAt_eq]; decide) (fixed_width x)
    exact Wp.jump (fetch (j := 219) hout eliminationBlock_rejected) hW
      (Wp.done ⟨by omega, ⟨hsame'.1.trans hsame.1, hsame'.2.trans hsame.2⟩, rfl⟩)
  | some p =>
    obtain ⟨Y, d⟩ := p
    simp only [ho, PivotExit, lt_irrefl, ite_false] at hout
    exact Wp.done ⟨by omega, PreservesRecord.trans hsame hsame', hout.1, hout.2.2⟩


private theorem width_bound (x : Instance) : bits (V x) + 1 ≤ 12 * (parameterSum x)^2 := by
  let s := parameterSum x
  have hs : 2 ≤ s := by dsimp [s, parameterSum]; omega
  have hs₂ : 4 ≤ s^2 := by nlinarith
  have hbc : x.bc ≤ 4*s^2+4 := by
    unfold Instance.bc Listing.Elimination.coeffBits
    have h₁ : x.t + x.n + 2 ≤ s := by dsimp [s, parameterSum]; omega
    have h₂ : x.b + x.t + 2 ≤ s := by dsimp [s, parameterSum]; omega
    have hm := Nat.mul_le_mul h₁ h₂
    nlinarith
  have haddr : candidateStart x.t x.n ≤ 64*s^2 := by
    have ht : x.t ≤ s := by dsimp [s, parameterSum]; omega
    have hn : x.n ≤ s := by dsimp [s, parameterSum]; omega
    have ht₂ := Nat.mul_le_mul ht ht
    have hn₂ := Nat.mul_le_mul hn hn
    simp only [candidateStart, eliminationStart]
    nlinarith
  have ha : 1024 + candidateStart x.t x.n ≤ 512*s^2 := by omega
  have hb : 512*s^2 ≤ 2^(9+s^2) := by
    rw [pow_add]
    exact Nat.mul_le_mul_left _ Nat.lt_two_pow_self.le
  have hp₁ : eliminationScratchBound x ≤ 2^(11*s^2) := Nat.pow_le_pow_right (by decide) (by omega)
  have hp₂ : 1024 + candidateStart x.t x.n ≤ 2^(11*s^2) :=
    ha.trans (hb.trans (Nat.pow_le_pow_right (by decide) (by omega)))
  have hv : V x ≤ 2^(11*s^2+1) := by
    rw [pow_succ]
    unfold V
    omega
  have hb' := Nat.size_le_size hv
  rw [Nat.size_pow] at hb'
  change (V x).size + 1 ≤ 12 * s^2
  omega

private theorem starts_with_charge {m b : ℕ} (n : ℕ) (G : ZMat m m) (gas : ℕ) :
    ((Listing.Elimination.proposeAndCertify b n G).run gas).2.val ≤ gas - 3 := by
  open Listing.Elimination in
  calc
    _ ≤ ((propose b n G).run gas).2.val := remainingFuel_bind_le _ _ _
    _ ≤ ((select (b := b) n G).run gas).2.val := remainingFuel_bind_le _ _ _
    _ ≤ ((grid (m := m) m m (inputWord (b := b) G)).run gas).2.val := remainingFuel_bind_le _ _ _
    _ ≤ gas - 3 := by
      unfold grid
      refine (remainingFuel_bind_le _ _ _).trans ?_
      by_cases h : 3 ≤ gas <;> simp [instr, h]

private theorem metered_width (x : Instance) :
    bits (V x) ≤ Listing.Elimination.wordBits x.t x.n x.b := by
  have hs : 2 ≤ parameterSum x := by unfold parameterSum; omega
  have hpow : (parameterSum x)^2 ≤ (parameterSum x)^8 :=
    Nat.pow_le_pow_right (by omega) (by decide)
  have h := width_bound x
  change bits (V x) ≤ 64 + 64*(parameterSum x)^8 + 4*x.bc + x.t + x.n + x.b
  omega

private theorem metered_time (x : Instance) {l r : ℕ} (hr : r ≤ x.t)
    (hl : l ≤ 4 + pivotSteps x * r) : l * (bits (V x) + 1)^2 ≤ eliminationCost x := by
  let s := parameterSum x
  have hs : 2 ≤ s := by dsimp [s, parameterSum]; omega
  have ht : x.t ≤ s := by dsimp [s, parameterSum]; omega
  have h₁ : l ≤ 64*s^3 := by
    have ht₂ := Nat.mul_le_mul ht ht
    have ht₃ := Nat.mul_le_mul ht₂ (hr.trans ht)
    have hr' := hr.trans ht
    have hp : s ≤ s^3 := by
      simpa using (Nat.pow_le_pow_right (by omega : 0 < s) (show 1 ≤ 3 by decide))
    have hp₀ : 4 ≤ s^3 := (show 4 ≤ 2^3 by decide).trans (Nat.pow_le_pow_left hs 3)
    have hcube : x.t*x.t*r ≤ s^3 := by simpa only [pow_succ, pow_zero, one_mul] using ht₃
    change l ≤ 4 + (11 + 26 * (2*x.t*x.t)) * r at hl
    calc
      l ≤ _ := hl
      _ = 4 + 11*r + 52*(x.t*x.t*r) := by ring
      _ ≤ 64*s^3 := by omega
  have h₂ : (bits (V x) + 1)^2 ≤ (12*s^2)^2 := Nat.pow_le_pow_left (width_bound x) 2
  have hpow : 512 ≤ s^9 := Nat.pow_le_pow_left hs 9
  have step_cost (a : ℕ) : 6 * (64 * a^3 * (12 * a^2)^2) = 55296 * a^7 := by ring
  have quota_cost (a : ℕ) : (4096 * a^9) * a^7 = (64 * a^8)^2 := by ring
  have h₃ : 6 * (l * (bits (V x) + 1)^2) ≤ (64*s^8)^2 := calc
    _ ≤ 6 * (64*s^3 * (12*s^2)^2) := Nat.mul_le_mul_left _ (Nat.mul_le_mul h₁ h₂)
    _ = 55296 * s^7 := step_cost s
    _ ≤ (4096 * s^9) * s^7 := Nat.mul_le_mul_right _ (by omega)
    _ = _ := quota_cost s
  apply (Nat.le_div_iff_mul_le (by decide)).mpr
  rw [Nat.mul_comm _ 6]
  refine h₃.trans ?_
  open Listing.Elimination in
  have hquota : 1 ≤ quota x.t x.n x.b := by
    unfold quota
    change 1 ≤ 64*s^8
    have hp : 1 ≤ s^8 := Nat.one_le_pow _ _ (by omega)
    omega
  have hleft : (Listing.Elimination.runWithFuel x.n x.b x.G).2.val ≤
      Listing.Elimination.quota x.t x.n x.b - 3 := by
    rw [Listing.Elimination.runWithFuel_eq]
    exact starts_with_charge x.n x.G _

  open Listing.Elimination in
  have hu : 1 ≤ quota x.t x.n x.b - (runWithFuel x.n x.b x.G).2.val := by
    omega
  open Listing.Elimination in
  have hcharge : (64*s^8)^2 ≤ wordCharge x.t x.n x.b := by
    apply Nat.pow_le_pow_left
    unfold Listing.Elimination.wordBits
    change 64*s^8 ≤ 64 + 64*s^8 + 4*x.bc + x.t + x.n + x.b + 1
    omega
  open Listing.Elimination in
  calc
    _ ≤ (quota x.t x.n x.b - (runWithFuel x.n x.b x.G).2.val) * wordCharge x.t x.n x.b :=
      by simpa only [Nat.one_mul] using Nat.mul_le_mul hu hcharge
    _ ≤ x.elimination.bitTime := Nat.le_add_left _ _

private abbrev arena (x : Instance) := Phase.elimination.cells x.t x.n

private theorem phase_subset (x : Instance) : phaseCells x ⊆ arena x := by
  intro a ha
  simp only [phaseCells, Finset.mem_union, Finset.mem_Ico] at ha
  simp only [arena, Phase.cells, Phase.arrays, Phase.registerBounds, Finset.mem_union]
  rcases ha with h | ⟨h₁, h₂⟩
  · exact Or.inl ((show pivotRegisters ⊆ Finset.Ico 56 104 by decide) h)
  · right
    simp only [Finset.mem_Ico]
    simp only [firstTableStart, secondTableStart, stride, candidateStart, Nat.mul_assoc] at h₁ h₂ ⊢
    omega

private theorem same_outside {x : Instance} {c c' : Config}
    (h : Agrees (phaseCells x) (V x) c c') (a : ℕ) (ha : a ∉ arena x) :
    c'.mem a = c.mem a ∧ (a ∈ c'.written ↔ a ∈ c.written) :=
  (h a).elim id fun hb => (ha (phase_subset x hb.1)).elim

private theorem space_preserved {x : Instance} {c c' : Config}
    (h : Agrees (phaseCells x) (V x) c c') (hs : EliminationSpace x c) :
    EliminationSpace x c' := by
  refine ⟨?_, ?_⟩
  · have hw : c'.written \ arena x = c.written \ arena x := by
      ext a
      simp only [Finset.mem_sdiff]
      by_cases ha : a ∈ arena x
      · simp [ha]
      · simp [ha, (same_outside h a ha).2]
    have h₁ := hs.1
    simp only [space] at h₁ ⊢
    rw [hw]
    convert h₁ using 1
    apply congrArg (_ + ·)
    apply Finset.sum_congr rfl
    intro a ha
    rw [(same_outside h a (Finset.mem_sdiff.mp ha).2).1]
  · intro a ha
    obtain ⟨hw, ha⟩ := Finset.mem_inter.mp ha
    rcases h a with ⟨hm, hw'⟩ | ⟨_, _, hv⟩
    · rw [hm]
      exact hs.2 a (Finset.mem_inter.mpr ⟨hw'.mp hw, ha⟩)
    · exact Nat.add_le_add_right ((bits_le_of_mem hv).trans (metered_width x)) 1

private theorem phase_keeps_reg {x : Instance} {c c' : Config} {l a : ℕ}
    (h : Runs listingProgram x.input (V x) (phaseCells x) c l c')
    (ha : a < 128) (hn : a ∉ pivotRegisters) : c'.mem a = c.mem a := by
  apply h.mem_eq_of_notMem
  simp only [phaseCells, Finset.mem_union, Finset.mem_Ico, not_or]
  exact ⟨hn, by have := firstTableStart_ge_128 x; omega⟩

private theorem state_preserved {x : Instance} {c c' : Config} {l : ℕ}
    (h : Runs listingProgram x.input (V x) (phaseCells x) c l c')
    (hs : EliminationState x c) : EliminationState x c' := by
  simpa (disch := decide) only [EliminationState, FirstSetupState, phase_keeps_reg h] using hs

private theorem rows_preserved {x : Instance} {c c' : Config} {l : ℕ} {rows : Array (Fin x.t)}
    (h : Runs listingProgram x.input (V x) (phaseCells x) c l c')
    (hr : HoldsRows x rows c) : HoldsRows x rows c' := by
  refine ⟨(phase_keeps_reg h (by decide) (by decide)).trans hr.1, hr.2.1, hr.2.2.1, ?_⟩
  intro a
  rw [h.mem_eq_of_notMem]
  · exact hr.2.2.2 a
  · have hl : eliminationStart x.n + a.val < firstTableStart x := by
      have := a.isLt.trans_le hr.2.1
      change eliminationStart x.n + a.val < eliminationStart x.n + x.t
      omega
    have ha : 128 ≤ eliminationStart x.n + a.val := by
      simp only [eliminationStart]
      omega
    have hs : pivotRegisters ⊆ Finset.range 128 := by decide
    simp only [phaseCells, Finset.mem_union, Finset.mem_Ico, not_or]
    exact ⟨fun hmem => (Nat.not_lt_of_ge ha) (Finset.mem_range.mp (hs hmem)), by omega⟩

private theorem pivot_grid {x : Instance} {c : Config} {r : ℕ} {A : Grid x.t x.bc}
    {d : Word x.bc} (hs : EliminationState x c) (h : PivotState x r A d c) :
    HoldsGrid x A c := by
  obtain ⟨a, b, hb, ha, hb', hg⟩ := h.buffers
  have h₀ : c.mem firstTableBase = firstTableStart x := hs.2.2.2.2.2.2.2.1
  have h₁ : c.mem secondTableBase = secondTableStart x := hs.2.2.2.2.2.2.2.2.1
  refine ⟨?_, ?_⟩
  · rcases hb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl ⟨ha.trans h₀.symm, hb'.trans h₁.symm⟩
    · exact Or.inr ⟨ha.trans h₁.symm, hb'.trans h₀.symm⟩
  · intro k
    rw [ha, Int.toNat_natCast]
    exact hg k

/-- Given the exact quotient block contract, the Gauss-Jordan phase computes the reduced table
and final pivot on success. On failure, it enters setup for the full search. -/
private theorem contract_of_exactQuotient {x : Instance} (hq : ExactQuotientBlock x) :
    GaussJordanContract x (optionElimination x) := by
  intro c rows A hpc hs hS hrows hA hr hc hwidth hlen
  obtain ⟨l, c', hrun, hl, hout, hpost⟩ :=
    run_phase hq hpc hs hrows.2.1 hrows.1 hA hr hc hwidth hlen
  have hall j (hj : j ≤ l) :
      EliminationSpace x ((next listingProgram x.input)^[j] c) :=
    space_preserved (hrun.agrees j hj) hS
  have hS' := hall l le_rfl
  rw [hrun.iterate] at hS'
  have hs' := state_preserved hrun hs
  refine ⟨l, c', ⟨hrun.iterate, hrun.defined, hrun.cost_sum.trans
    (metered_time x hrows.2.1 hl), fun j hj => eliminationSpace_le (hall j hj)⟩,
    hs', hS', hout.1, hout.2, ?_⟩
  simp only [optionElimination]
  cases he : EliminationOption.gaussJordan rows.size A with
  | none => simpa only [he, PhaseExit] using hpost
  | some z =>
    obtain ⟨Y, d⟩ := z
    simp only [he, PhaseExit] at hpost
    obtain ⟨hpc', hY, hC, hState⟩ := hpost
    exact ⟨hpc', rows_preserved hrun hrows, pivot_grid hs' hState, hY, hC,
      hState.width, hState.previous⟩

private theorem run_exactQuotient (x : Instance) : ExactQuotientBlock x := by
  intro c p v a b d hpc hp hv ha hb hd hpos hneg
  have placed : Placed listingProgram (eliminationAt + 129)
      (Code.Elimination.exactQuotient eliminationRejectAt) := by
    intro j hj
    change j < 9 at hj
    rw [Nat.add_assoc, elimination_placed]
    · interval_cases j <;> rfl
    · have hlen : 138 ≤ eliminationBlock.length := by rw [eliminationBlock_length]; decide
      omega
  have hV : 2 * (2 ^ x.bc) ^ 2 ≤ V x :=
    (twice_coefficientCap_sq_le_eliminationScratchBound x).trans (by unfold V; omega)
  have hfixed : 1024 ≤ V x := by unfold V; omega
  refine (exactQuotient_wp (I := x.input) (A := quotientRegisters) p v a b d placed hpc hV
    ((by decide : 84 ≤ 1024).trans hfixed) ((by decide : eliminationRejectAt ≤ 1024).trans hfixed)
    (by decide) (by decide) (by decide) (by decide) hp hv ha hb hd hpos hneg).mono ?_
  rintro k c' ⟨hk, hcur, hrec, _, hvalue⟩
  refine ⟨hk, ⟨hcur, hrec⟩, ?_⟩
  have hquot :
      (if d.val = 0 ∨ (p.val * v.val - a.val * b.val) % d.val ≠ 0 then none
        else EliminationOption.word x.bc ((p.val * v.val - a.val * b.val) / d.val)) =
      quotient x.bc p v a b d := rfl
  dsimp only at hvalue
  rw [hquot] at hvalue
  cases hq : quotient x.bc p v a b d with
  | none => simpa only [ValueAt, hq] using hvalue
  | some w => simpa only [ValueAt, hq, Nat.add_assoc, Nat.reduceAdd] using hvalue

/-- The machine runs fraction-free Gauss-Jordan on the augmented table. -/
theorem contract (x : Instance) : GaussJordanContract x (optionElimination x) :=
  contract_of_exactQuotient (run_exactQuotient x)

end GaussJordan

end HadamardCount.Listing.Machine
