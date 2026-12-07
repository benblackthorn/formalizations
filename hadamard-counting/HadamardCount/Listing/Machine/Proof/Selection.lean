/-
Copyright (c) 2026 Benedek Blackthorn. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HadamardCount.Listing.Machine.Contracts
import HadamardCount.Listing.Machine.Proof.SelectionFill
import HadamardCount.Listing.Machine.Proof.EliminationSetup

/-!
# Pivot selection

The machine selects pivot rows in order and updates the Schur table in the other buffer.
-/

public section

namespace HadamardCount.Listing.Machine

open Code Code.Reg
open Listing.Elimination (Word Grid Schur quotient_scratch_bound)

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


/-- The quotient block writes only the two products, remainder and quotient registers.
A zero divisor, nonzero remainder or quotient outside the coefficient cap takes the
failure jump. On success, the quotient register holds the checked word. -/
theorem exactQuotient_wp {P : Program} {I : ℕ → ℤ} {eliminationScratchBound base failAt : ℕ}
    {A : Finset ℕ} {c : Config} {b : ℕ} (p x a u d : Word b)
    (placed : Placed P base (Code.Elimination.exactQuotient failAt)) (hpc : c.pc = base)
    (hV : 2 * (2 ^ b) ^ 2 ≤ eliminationScratchBound)
    (hreg : 84 ≤ eliminationScratchBound) (hfail : failAt ≤ eliminationScratchBound)
    (hY : workY ∈ A) (hZ : workZ ∈ A) (hR : remainder ∈ A) (hQ : quotientValue ∈ A)
    (hp : c.mem pivot = p.val) (hx : c.mem workX = x.val)
    (ha : c.mem workA = a.val) (hu : c.mem workC = u.val)
    (hd : c.mem previousPivot = d.val)
    (hpos : c.mem positiveCap = (2 : ℤ) ^ b) (hneg : c.mem negativeCap = -(2 : ℤ) ^ b) :
    Wp P I eliminationScratchBound A c fun steps c' =>
      steps ≤ 9 ∧ c'.current = c.current ∧ c'.records = c.records ∧
      (∀ j, j ≠ workY → j ≠ workZ → j ≠ remainder → j ≠ quotientValue →
        c'.mem j = c.mem j) ∧
      let z := p.val * x.val - a.val * u.val
      match if d.val = 0 ∨ z % d.val ≠ 0 then none else EliminationOption.word b (z / d.val) with
      | none => c'.pc = failAt
      | some q => c'.pc = base + 9 ∧ c'.mem quotientValue = q.val := by
  let z := p.val * x.val - a.val * u.val
  have hcap : 2 ^ b ≤ eliminationScratchBound := (cap_le_scratch b).trans hV
  have hb : (2 : ℤ) ^ b ≤ (eliminationScratchBound : ℤ) := by exact_mod_cast hcap
  have hcp : 0 ≤ (2 : ℤ) ^ b := by positivity
  have bp := signedBounds (p.property.trans hcap)
  have bx := signedBounds (x.property.trans hcap)
  have ba := signedBounds (a.property.trans hcap)
  have bu := signedBounds (u.property.trans hcap)
  have bd := signedBounds (d.property.trans hcap)
  have mulFits (v w : Word b) : (v.val * w.val).natAbs ≤ eliminationScratchBound := by
    rw [Int.natAbs_mul]
    exact (Nat.mul_le_mul v.property w.property).trans (by rw [pow_two] at hV; omega)
  have bpx := signedBounds (mulFits p x)
  have bau := signedBounds (mulFits a u)
  have hz : z.natAbs ≤ eliminationScratchBound := (quotient_scratch_bound p x a u).trans hV
  have bz := signedBounds hz
  have hzDef : p.val * x.val - a.val * u.val = z := rfl
  have f0 := placed.fetch (i := 0) (ins := .compute .mul workY (reg pivot) (reg workX)) rfl
  have f1 := placed.fetch (i := 1) (ins := .compute .mul workZ (reg workA) (reg workC)) rfl
  have f2 := placed.fetch (i := 2) (ins := .compute .sub workZ (reg workY) (reg workZ)) rfl
  have f3 := placed.fetch (i := 3) (ins := .jumpIf .eq (reg previousPivot) (lit 0) failAt) rfl
  have f4 := placed.fetch (i := 4)
    (ins := .compute .mod remainder (reg workZ) (reg previousPivot)) rfl
  have f5 := placed.fetch (i := 5) (ins := .jumpIf .ne (reg remainder) (lit 0) failAt) rfl
  have f6 := placed.fetch (i := 6)
    (ins := .compute .div quotientValue (reg workZ) (reg previousPivot)) rfl
  have f7 := placed.fetch (i := 7)
    (ins := .jumpIf .gt (reg quotientValue) (reg positiveCap) failAt) rfl
  have f8 := placed.fetch (i := 8)
    (ins := .jumpIf .lt (reg quotientValue) (reg negativeCap) failAt) rfl
  refine Wp.compute (by rw [hpc]; exact f0) (v := p.val * x.val) ?_ ?_ hY ?_
  · simp [ArithOp.apply, hp, hx]
  · selection_fit [hp, hx]
  refine Wp.compute (by rw [hpc]; exact f1) (v := a.val * u.val) ?_ ?_ hZ ?_
  · simp (disch := (first | assumption | decide)) [Config.write, ArithOp.apply, ha, hu]
  · selection_fit [Config.write, ha, hu]
  refine Wp.compute (by rw [hpc]; exact f2) (v := z) ?_ ?_ hZ ?_
  · simp (disch := (first | assumption | decide)) [Config.write, ArithOp.apply, hzDef]
  · selection_fit [Config.write]
  by_cases zero : d.val = 0
  · refine Wp.jumpIf_pos (by rw [hpc]; exact f3) ?_ ?_ ?_
    · selection_cond [hd, zero]
    · selection_fit [hd]
    apply Wp.done
    simp [hzDef, zero, Config.write]; intros; simp [*]
  · refine Wp.jumpIf_neg (by rw [hpc]; exact f3) ?_ ?_ ?_
    · selection_cond [hd, zero]
    · selection_fit [hd]
    have br0 := Int.emod_nonneg z zero
    have br1 := Int.emod_lt z zero
    have bda := d.property.trans hcap
    refine Wp.compute (by rw [hpc]; exact f4) (v := z % d.val) ?_ ?_ hR ?_
    · simp (disch := (first | assumption | decide)) [ArithOp.apply, Config.write, hd, zero]
    · selection_fit [Config.write, hd, hzDef]
    by_cases rem : z % d.val = 0
    · refine Wp.jumpIf_neg (by rw [hpc]; exact f5) ?_ ?_ ?_
      · selection_cond [rem]
      · selection_fit []
      have bq := signedBounds ((Int.natAbs_ediv_le_natAbs z d.val).trans hz)
      refine Wp.compute (by rw [hpc]; exact f6) (v := z / d.val) ?_ ?_ hQ ?_
      · simp (disch := (first | assumption | decide)) [ArithOp.apply, Config.write, hd, zero]
      · selection_fit [Config.write, hd, hzDef]
      by_cases large : (2 : ℤ) ^ b < z / d.val
      · refine Wp.jumpIf_pos (by rw [hpc]; exact f7) ?_ ?_ ?_
        · selection_cond [hpos, large]
        · selection_fit [hpos]
        have outside : ¬ (z / d.val).natAbs ≤ 2 ^ b := by
          intro h
          exact (not_lt_of_ge (signedBounds h).2) (by exact_mod_cast large)
        apply Wp.done
        simp (disch := (first | assumption | decide)) [Config.write, hzDef, zero, rem,
          EliminationOption.word, outside]
        intros; simp [*]
      · refine Wp.jumpIf_neg (by rw [hpc]; exact f7) ?_ ?_ ?_
        · selection_cond [hpos, large]
        · selection_fit [hpos]
        by_cases small : z / d.val < -(2 : ℤ) ^ b
        · refine Wp.jumpIf_pos (by rw [hpc]; exact f8) ?_ ?_ ?_
          · selection_cond [hneg, small]
          · selection_fit [hneg]
          have outside : ¬ (z / d.val).natAbs ≤ 2 ^ b := by
            intro h
            exact (not_lt_of_ge (signedBounds h).1) (by exact_mod_cast small)
          apply Wp.done
          simp (disch := (first | assumption | decide)) [Config.write, hzDef, zero, rem,
            EliminationOption.word, outside]
          intros; simp [*]
        · refine Wp.jumpIf_neg (by rw [hpc]; exact f8) ?_ ?_ ?_
          · selection_cond [hneg, small]
          · selection_fit [hneg]
          have inside : (z / d.val).natAbs ≤ 2 ^ b := by
            have hlow : -((2 ^ b : ℕ) : ℤ) ≤ z / d.val := by exact_mod_cast not_lt.mp small
            have hhigh : z / d.val ≤ ((2 ^ b : ℕ) : ℤ) := by exact_mod_cast not_lt.mp large
            omega
          apply Wp.done
          simp (disch := (first | assumption | decide)) [Config.write, hzDef, zero, rem,
            EliminationOption.word, inside, hpc, Nat.add_assoc]
          intros; simp [*]
    · refine Wp.jumpIf_pos (by rw [hpc]; exact f5) ?_ ?_ ?_
      · selection_cond [rem]
      · selection_fit []
      apply Wp.done
      simp (disch := (first | assumption | decide)) [Config.write, hzDef, zero, rem]
      intros; simp [*]


namespace SelectionProof

private def schurCells (x : Instance) (A : Grid x.t x.bc) (k : Fin x.t) (p d : Word x.bc)
    (i : Fin (x.t * x.t)) : Option (Word x.bc) :=
  EliminationOption.update A k.val p d (i.val / x.t) (i.val % x.t)

private def schurScratch : Finset ℕ :=
  {tableIndex, tableRow, tableColumn, tableOffset, workX, workA, workC, workY, workZ,
    remainder, quotientValue}

private theorem schurIndices :
    Placed listingProgram (eliminationAt + 59)
      (Code.Elimination.gridIndices tableRow tableColumn (inp 0)) :=
  subblock rfl (by intro i hi; change i < 2 at hi; interval_cases i <;> rfl)

private theorem schurReadX :
    Placed listingProgram (eliminationAt + 61)
      (Code.Elimination.gridRead workX (reg tableRow) (inp 0) (reg tableColumn)) :=
  subblock rfl (by intro i hi; change i < 3 at hi; interval_cases i <;> rfl)

private theorem schurReadA :
    Placed listingProgram (eliminationAt + 64)
      (Code.Elimination.gridRead workA (reg tableRow) (inp 0) (reg pivotIndex)) :=
  subblock rfl (by intro i hi; change i < 3 at hi; interval_cases i <;> rfl)

private theorem schurReadC :
    Placed listingProgram (eliminationAt + 67)
      (Code.Elimination.gridRead workC (reg pivotIndex) (inp 0) (reg tableColumn)) :=
  subblock rfl (by intro i hi; change i < 3 at hi; interval_cases i <;> rfl)

private theorem schurQuotient :
    Placed listingProgram (eliminationAt + 70)
      (Code.Elimination.exactQuotient (Code.Elimination.rejected eliminationAt)) :=
  subblock rfl (by intro i hi; change i < 9 at hi; interval_cases i <;> rfl)

private theorem schurStore :
    Placed listingProgram (eliminationAt + 79)
      (Code.Elimination.fill writeTable quotientValue (reg gramCells)
        (Code.Elimination.updateSchurCell eliminationAt)) :=
  subblock rfl (by intro i hi; change i < 3 at hi; interval_cases i <;> rfl)

private theorem writeTable_address {x : Instance} {c : Config}
    (hs : EliminationState x c) (ht : TableBases c)
    {v : ℕ} (hv : v < 2 * x.t * x.t) :
    (c.mem writeTable).toNat + v ∈ Phase.elimination.arrays x.t x.n := by
  obtain ⟨_, hb⟩ | ⟨_, hb⟩ := bases_values hs ht
  · simpa only [hb, Int.toNat_natCast] using secondTable_address x hv
  · simpa only [hb, Int.toNat_natCast] using firstTable_address x hv

private theorem writeTable_cast {x : Instance} {c : Config}
    (hs : EliminationState x c) (ht : TableBases c) :
    (((c.mem writeTable).toNat : ℕ) : ℤ) = c.mem writeTable := by
  obtain ⟨_, hb⟩ | ⟨_, hb⟩ := bases_values hs ht <;> rw [hb, Int.toNat_natCast]

private theorem holdsGrid_unchanged {x : Instance} {c c' : Config} {A : Grid x.t x.bc}
    (h : HoldsGrid x A c) (hs : EliminationState x c)
    (hf : ∀ a, 132 ≤ a → c'.mem a = c.mem a)
    (hr : c'.mem readTable = c.mem readTable) (hw : c'.mem writeTable = c.mem writeTable)
    (hf0 : c'.mem firstTableBase = c.mem firstTableBase)
    (hf1 : c'.mem secondTableBase = c.mem secondTableBase) : HoldsGrid x A c' := by
  constructor
  · simpa [TableBases, hr, hw, hf0, hf1] using h.1
  · intro k
    rw [hr, hf _]
    · exact h.2 k
    · have hstart := (Finset.mem_Ico.mp (grid_address hs h k)).1
      unfold eliminationStart at hstart
      omega

private theorem holdsGrid_reads {x : Instance} {c c' : Config} {A : Grid x.t x.bc}
    (h : HoldsGrid x A c) (hs : EliminationState x c)
    (hf : ∀ a, a ≠ tableOffset → a ≠ workX → a ≠ workA → a ≠ workC →
      a ≠ tableColumn → a ≠ tableRow → c'.mem a = c.mem a) : HoldsGrid x A c' := by
  apply holdsGrid_unchanged h hs (fun a ha => ?_) <;> try
    (exact hf _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  have hn (k : ℕ) (hk : k < 132) : a ≠ k := by omega
  exact hf a (hn _ (by decide)) (hn _ (by decide)) (hn _ (by decide))
    (hn _ (by decide)) (hn _ (by decide)) (hn _ (by decide))

private theorem schurCell {x : Instance} {c : Config} (A : Grid x.t x.bc)
    (ar : A.rows = x.t) (ac : A.cols = x.t) (k : Fin x.t) (p d : Word x.bc)
    (i : Fin (x.t * x.t)) (dst : ℕ)
    (hpc : c.pc = Code.Elimination.updateSchurCell eliminationAt)
    (hs : EliminationState x c) (hA : HoldsGrid x A c) (hi : c.mem tableIndex = i.val)
    (hk : c.mem pivotIndex = k.val) (hp : c.mem pivot = p.val)
    (hd : c.mem previousPivot = d.val) (hb : c.mem writeTable = dst) :
    selWp x c fun steps c' =>
      steps ≤ 23 ∧ c'.current = c.current ∧ c'.records = c.records ∧
      match schurCells x A k p d i with
      | none => c'.pc = Code.Elimination.rejected eliminationAt
      | some v =>
        c'.pc = (if i.val + 1 < x.t * x.t then Code.Elimination.updateSchurCell eliminationAt
          else eliminationAt + 82) ∧ c'.mem tableIndex = (i.val + 1 : ℕ) ∧
        c'.mem (dst + i.val) = v.val ∧
        ∀ a, a ∉ schurScratch → a ≠ dst + i.val → c'.mem a = c.mem a := by
  let r : Fin x.t := ⟨i.val / x.t, (cellIndices i).1⟩
  let s : Fin x.t := ⟨i.val % x.t, (cellIndices i).2.1⟩
  let word (r s : Fin x.t) :=
    A.words.get ⟨r.val * A.cols + s.val, rowIndex_lt
      (by simp [ar]) (by simp [ac])⟩
  refine (withState (gridIndices_wp i schurIndices hpc hi)).bind ?_
  rintro n₁ c₁ ⟨⟨rfl, pc₁, cur₁, rec₁, mem₁⟩, f₁⟩
  have hs₁ := keeps_eliminationState f₁ hs
  have m₁ (a : ℕ) (ha : a ≠ tableColumn) (hb : a ≠ tableRow) :
      c₁.mem a = c.mem a := by simp [mem₁, Function.update_of_ne ha, Function.update_of_ne hb]
  have g₁ := holdsGrid_reads hA hs (fun a _ _ _ _ hc hr => m₁ a hc hr)
  have row₁ : c₁.mem tableRow = r.val := by
    simp (disch := decide) [mem₁, r, Function.update_of_ne]
  have col₁ : c₁.mem tableColumn = s.val := by simp [mem₁, s]
  refine (withState (gridRead_wp r s A ar ac schurReadX pc₁ hs₁ g₁ row₁ col₁
    (by decide) (by decide) (by decide) (by decide) (by decide))).bind ?_
  rintro n₂ c₂ ⟨⟨rfl, pc₂, cur₂, rec₂, v₂, m₂⟩, f₂⟩
  have hs₂ := keeps_eliminationState f₂ hs₁
  have g₂ := holdsGrid_reads g₁ hs₁ (fun a ho hx _ _ _ _ => m₂ a ho hx)
  have row₂ : c₂.mem tableRow = r.val := (m₂ _ (by decide) (by decide)).trans row₁
  have piv₂ : c₂.mem pivotIndex = k.val := by
    rw [m₂ _ (by decide) (by decide), m₁ _ (by decide) (by decide), hk]
  refine (withState (gridRead_wp r k A ar ac schurReadA pc₂ hs₂ g₂ row₂ piv₂
    (by decide) (by decide) (by decide) (by decide) (by decide))).bind ?_
  rintro n₃ c₃ ⟨⟨rfl, pc₃, cur₃, rec₃, v₃, m₃⟩, f₃⟩
  have hs₃ := keeps_eliminationState f₃ hs₂
  have g₃ := holdsGrid_reads g₂ hs₂ (fun a ho _ ha _ _ _ => m₃ a ho ha)
  have piv₃ : c₃.mem pivotIndex = k.val := (m₃ _ (by decide) (by decide)).trans piv₂
  have col₃ : c₃.mem tableColumn = s.val := by
    rw [m₃ _ (by decide) (by decide), m₂ _ (by decide) (by decide), col₁]
  refine (withState (gridRead_wp k s A ar ac schurReadC pc₃ hs₃ g₃ piv₃ col₃
    (by decide) (by decide) (by decide) (by decide) (by decide))).bind ?_
  rintro n₄ c₄ ⟨⟨rfl, pc₄, cur₄, rec₄, v₄, m₄⟩, f₄⟩
  have hs₄ := keeps_eliminationState f₄ hs₃
  obtain ⟨_, _, _, hpos, hneg, hcnt, _⟩ := show EliminationState x c₄ from hs₄
  have p₄ : c₄.mem pivot = p.val := by
    rw [m₄ _ (by decide) (by decide), m₃ _ (by decide) (by decide),
      m₂ _ (by decide) (by decide), m₁ _ (by decide) (by decide), hp]
  have d₄ : c₄.mem previousPivot = d.val := by
    rw [m₄ _ (by decide) (by decide), m₃ _ (by decide) (by decide),
      m₂ _ (by decide) (by decide), m₁ _ (by decide) (by decide), hd]
  have x₄ : c₄.mem workX = (word r s).val := by
    rw [m₄ _ (by decide) (by decide), m₃ _ (by decide) (by decide), v₂]
  have a₄ : c₄.mem workA = (word r k).val := by rw [m₄ _ (by decide) (by decide), v₃]
  have c₄v : c₄.mem workC = (word k s).val := v₄
  have hl := labelFits x
  have hread (a b : Fin x.t) : EliminationOption.read A a b = some (word a b) :=
    readWord A a b (by simp [ar]) (by simp [ac])
  let z := p.val * (word r s).val - (word r k).val * (word k s).val
  let out := if d.val = 0 ∨ z % d.val ≠ 0 then none else EliminationOption.word x.bc (z / d.val)
  have hout : schurCells x A k p d i = out := by
    unfold schurCells EliminationOption.update
    change (do
      let xx ← EliminationOption.read A r s
      let aa ← EliminationOption.read A r k
      let cc ← EliminationOption.read A k s
      if d.val = 0 ∨ (p.val * xx.val - aa.val * cc.val) % d.val ≠ 0 then none
      else EliminationOption.word x.bc ((p.val * xx.val - aa.val * cc.val) / d.val)) = out
    rw [hread r s, hread r k, hread k s]
    rfl
  have run := exactQuotient_wp (I := x.input)
    (eliminationScratchBound := eliminationScratchBound x) (A := selectionCells x)
    p (word r s) (word r k) (word k s) d schurQuotient pc₄
    (twice_coefficientCap_sq_le_eliminationScratchBound x)
    (by omega : 84 ≤ eliminationScratchBound x)
    (by change 260 ≤ eliminationScratchBound x; omega)
    (writeReg _ (by decide)) (writeReg _ (by decide)) (writeReg _ (by decide))
    (writeReg _ (by decide)) p₄ x₄ a₄ c₄v d₄ hpos hneg
  rw [hout]
  refine (withState run).bind ?_
  intro n₅ c₅ ⟨⟨hn₅, cur₅, rec₅, m₅, hq⟩, f₅⟩
  have allCur := cur₅.trans (cur₄.trans (cur₃.trans (cur₂.trans cur₁)))
  have allRec := rec₅.trans (rec₄.trans (rec₃.trans (rec₂.trans rec₁)))
  have same (a : ℕ) (ha : a ∉ schurScratch) : c₅.mem a = c.mem a := by
    simp only [schurScratch, Finset.mem_insert, Finset.mem_singleton, not_or] at ha
    obtain ⟨_, hr, hc, ho, hx, haa, hcc, hy, hz, hrem, hqv⟩ := ha
    rw [m₅ _ hy hz hrem hqv, m₄ _ ho hcc, m₃ _ ho haa, m₂ _ ho hx, m₁ _ hc hr]
  dsimp only at hq
  split at hq
  · rename_i he
    have hresult : out = none := by simpa only [out, z] using he
    rw [hresult]
    exact Wp.done ⟨by omega, allCur, allRec, hq⟩
  · rename_i v he
    have hresult : out = some v := by simpa only [out, z] using he
    rw [hresult]
    obtain ⟨pc₅, hv₅⟩ := hq
    have hkeep (a : ℕ) (ha : a ≠ tableRow) (hb : a ≠ tableColumn)
        (hc : a ≠ tableOffset) (hx : a ≠ workX) (hd : a ≠ workA)
        (he : a ≠ workC) (hy : a ≠ workY) (hz : a ≠ workZ)
        (hr : a ≠ remainder) (hq : a ≠ quotientValue) :
        c₅.mem a = c.mem a := by
      rw [m₅ _ hy hz hr hq, m₄ _ hc he, m₃ _ hc hd, m₂ _ hc hx, m₁ _ hb ha]
    have hi₅ : c₅.mem tableIndex = i.val :=
      (hkeep _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide)).trans hi
    have hb₅ : c₅.mem writeTable = dst := (same _ (by decide)).trans hb
    have hs₅ := keeps_eliminationState f₅ hs₄
    have ht₅ : c₅.mem gramCells = (x.t * x.t : ℕ) := by
      exact_mod_cast hs₅.2.2.2.2.2.1
    have hi2 : i.val < 2 * x.t * x.t :=
      i.isLt.trans_le (by rw [Nat.mul_assoc]; omega)
    have ha := writeTable_address hs hA.1 hi2
    rw [hb, Int.toNat_natCast] at ha
    refine (gridFill_wp i v schurStore pc₅ hi₅ hv₅ hb₅ ht₅
      (by decide) (by decide) (by decide) ha).mono ?_
    rintro n₆ c₆ ⟨rfl, p₆, hm, cur₆, rec₆⟩
    refine ⟨by omega, cur₆.trans allCur, rec₆.trans allRec, p₆, ?_, ?_, ?_⟩
    · rw [hm, Function.update_self]
    · have haddr := (Finset.mem_Ico.mp ha).1
      unfold eliminationStart at haddr
      have hne : dst + i.val ≠ tableIndex := by change _ ≠ 71; omega
      simp [hm, Function.update_of_ne hne]
    · intro a han hne
      have hat : a ≠ tableIndex := by
        intro he
        subst a
        exact han (by decide)
      rw [hm, Function.update_of_ne hat, Function.update_of_ne hne, same a han]

private theorem holdsRows_unchanged {x : Instance} {c c' : Config} {rows : Array (Fin x.t)}
    (h : HoldsRows x rows c) (hr : c'.mem rank = c.mem rank)
    (hm : ∀ i < rows.size, c'.mem (eliminationStart x.n + i) = c.mem (eliminationStart x.n + i)) :
    HoldsRows x rows c' :=
  ⟨hr.trans h.1, h.2.1, h.2.2.1, fun i => (hm i.val i.isLt).trans (h.2.2.2 i)⟩

private theorem schurScratch_lt {a : ℕ} (h : a ∈ schurScratch) : a < 132 := by
  simp only [schurScratch, Finset.mem_insert, Finset.mem_singleton] at h
  obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl := h <;> decide

private theorem schurState {x : Instance} {c c' : Config} {A : Grid x.t x.bc}
    {rows : Array (Fin x.t)} {k : Fin (x.t * x.t)} {dst : ℕ}
    (hs : EliminationState x c) (hg : HoldsGrid x A c) (hr : HoldsRows x rows c)
    (hbase : c.mem writeTable = dst)
    (hf : ∀ a, a ∉ schurScratch → a ≠ dst + k.val → c'.mem a = c.mem a) :
    HoldsGrid x A c' ∧ HoldsRows x rows c' ∧
    c'.mem pivotIndex = c.mem pivotIndex ∧ c'.mem pivot = c.mem pivot ∧
    c'.mem previousPivot = c.mem previousPivot ∧ c'.mem writeTable = dst := by
  have hk2 : k.val < 2 * x.t * x.t := k.isLt.trans_le (by rw [Nat.mul_assoc]; omega)
  have ha := writeTable_address hs hg.1 hk2
  rw [hbase, Int.toNat_natCast] at ha
  have hd : 132 ≤ dst + k.val := by
    have h := (Finset.mem_Ico.mp ha).1
    unfold eliminationStart at h
    omega
  have hreg (a : ℕ) (ha' : a < 132) (hna : a ∉ schurScratch) :
      c'.mem a = c.mem a := hf a hna (by omega)
  have hread := hreg readTable (by decide) (by decide)
  have hwrite := hreg writeTable (by decide) (by decide)
  have hfirst := hreg firstTableBase (by decide) (by decide)
  have hsecond := hreg secondTableBase (by decide) (by decide)
  refine ⟨⟨by simpa [TableBases, hread, hwrite, hfirst, hsecond] using hg.1, ?_⟩,
    holdsRows_unchanged hr (hreg rank (by decide) (by decide)) ?_,
    hreg pivotIndex (by decide) (by decide), hreg pivot (by decide) (by decide),
    hreg previousPivot (by decide) (by decide), hwrite.trans hbase⟩
  · intro j
    rw [hread]
    have hlow := (Finset.mem_Ico.mp (grid_address hs hg j)).1
    have hdisj := tables_disjoint hs hg.1 (i := j.val) (j := k.val)
      (j.isLt.trans_le (by simpa using A.cells)) hk2
    rw [hbase, Int.toNat_natCast] at hdisj
    exact (hf _ (fun h => by
      have hh := schurScratch_lt h
      unfold eliminationStart at hlow
      omega) hdisj).trans (hg.2 j)
  · intro j hj
    have hn : 132 ≤ eliminationStart x.n := by unfold eliminationStart; omega
    apply hf
    · intro hm
      have := schurScratch_lt hm
      omega
    · obtain ⟨_, hb⟩ | ⟨_, hb⟩ := bases_values hs hg.1
      · have he : dst = secondTableStart x := Int.ofNat.inj (hbase.symm.trans hb)
        rw [he]
        unfold secondTableStart firstTableStart
        have hlt := hr.2.1
        omega
      · have he : dst = firstTableStart x := Int.ofNat.inj (hbase.symm.trans hb)
        rw [he]
        unfold firstTableStart
        have hlt := hr.2.1
        omega

private theorem gridUpdate {x : Instance} {c : Config} (A : Grid x.t x.bc)
    (ar : A.rows = x.t) (ac : A.cols = x.t) (k : Fin x.t) (p d : Word x.bc)
    (rows : Array (Fin x.t))
    (hpc : c.pc = Code.Elimination.updateSchurCell eliminationAt) (hs : EliminationState x c)
    (hA : HoldsGrid x A c) (hr : HoldsRows x rows c) (hidx : c.mem tableIndex = 0)
    (hk : c.mem pivotIndex = k.val) (hp : c.mem pivot = p.val) (hd : c.mem previousPivot = d.val) :
    selWp x c fun steps c' =>
      steps ≤ 23 * (x.t * x.t) + 4 ∧ c'.current = c.current ∧ c'.records = c.records ∧
      match EliminationOption.grid x.t x.t (EliminationOption.update A k.val p d) with
      | none => c'.pc = Code.Elimination.rejected eliminationAt
      | some B =>
        c'.pc = Code.Elimination.nextSelection eliminationAt ∧ HoldsGrid x B c' ∧
        HoldsRows x rows c' ∧ c'.mem previousPivot = p.val ∧ c'.mem pivotIndex = k.val := by
  let dst := (c.mem writeTable).toNat
  let f := schurCells x A k p d
  let keep (c' : Config) := EliminationState x c' ∧ HoldsGrid x A c' ∧ HoldsRows x rows c' ∧
    c'.mem pivotIndex = k.val ∧ c'.mem pivot = p.val ∧ c'.mem previousPivot = d.val ∧
    c'.mem writeTable = dst
  have hb : c.mem writeTable = dst := (writeTable_cast hs hA.1).symm
  have hnonempty : 0 < x.t * x.t :=
    Nat.mul_pos (Nat.zero_lt_of_lt k.isLt) (Nat.zero_lt_of_lt k.isLt)
  have hlo : c.pc = (if 0 < x.t * x.t then Code.Elimination.updateSchurCell eliminationAt
      else eliminationAt + 82) := by simpa [hnonempty] using hpc
  have hstep : ∀ (i : Fin (x.t * x.t)) (c₁ : Config),
      c₁.pc = Code.Elimination.updateSchurCell eliminationAt →
      c₁.mem tableIndex = (i.val : ℤ) → keep c₁ →
      selWp x c₁ fun steps c₂ =>
        steps ≤ 23 ∧ c₂.current = c₁.current ∧ c₂.records = c₁.records ∧
        match f i with
        | none => c₂.pc = Code.Elimination.rejected eliminationAt
        | some w =>
          c₂.pc = (if i.val + 1 < x.t * x.t then Code.Elimination.updateSchurCell eliminationAt
            else eliminationAt + 82) ∧ c₂.mem tableIndex = (i.val + 1 : ℕ) ∧
          c₂.mem (dst + i.val) = w.val ∧
          (∀ j : Fin (x.t * x.t), j.val < i.val → c₂.mem (dst + j.val) = c₁.mem (dst + j.val)) ∧
          keep c₂ := by
    intro i c₁ hpc₁ hi ⟨hs₁, hg₁, hr₁, hk₁, hp₁, hd₁, hb₁⟩
    refine (withState (schurCell A ar ac k p d i dst hpc₁ hs₁ hg₁ hi hk₁ hp₁ hd₁ hb₁)).mono ?_
    intro steps c₂ ⟨⟨ht, hcur, hrec, he⟩, hkeep⟩
    refine ⟨ht, hcur, hrec, ?_⟩
    cases hf : f i with
    | none => simpa [f, hf] using he
    | some w =>
      change (match f i with | none => _ | some v => _) at he
      rw [hf] at he
      obtain ⟨hpc₂, hidx₂, hm₂, hmem₂⟩ := he
      obtain ⟨hg₂, hr₂, hk₂, hp₂, hd₂, hb₂⟩ := schurState hs₁ hg₁ hr₁ hb₁ hmem₂
      refine ⟨hpc₂, hidx₂, hm₂, ?_, keeps_eliminationState hkeep hs₁, hg₂, hr₂,
        hk₂.trans hk₁, hp₂.trans hp₁, hd₂.trans hd₁, hb₂⟩
      intro j hj
      apply hmem₂
      · have ha := writeTable_address hs₁ hg₁.1
          (j.isLt.trans_le (by rw [Nat.mul_assoc]; omega))
        have hn := (Finset.mem_Ico.mp ha).1
        rw [hb₁, Int.toNat_natCast] at hn
        unfold eliminationStart at hn
        exact fun hc => by have hlt := schurScratch_lt hc; omega
      · omega
  refine (fillLoop f dst _ _ 23 keep hstep 0 (Nat.zero_le _) c hlo hidx
    (by simp [fillPrefix]) ⟨hs, hA, hr, hk, hp, hd, hb⟩).bind ?_
  intro steps c' ⟨ht, hcur, hrec, he⟩
  have hh : x.t ≤ x.t ∧ x.t ≤ 2 * x.t := ⟨le_rfl, by omega⟩
  unfold EliminationOption.grid
  rw [dite_eq_left hh]
  change Wp _ _ _ _ c' (fun n c'' => _ ∧ _ ∧ _ ∧ match
    (Vector.ofFnM f).bind (fun v => some (⟨x.t, x.t, hh.1, hh.2, v⟩ : Grid x.t x.bc))
    with | none => _ | some B => _)
  cases hval : Vector.ofFnM f with
  | none =>
    exact Wp.done ⟨by omega, hcur, hrec, by simpa [hval] using he⟩
  | some values =>
    rw [hval] at he
    obtain ⟨hpc', ⟨hs', hg', hr', hk', hp', hd', hb'⟩, hm⟩ := he
    let B : Grid x.t x.bc := ⟨x.t, x.t, hh.1, hh.2, values⟩
    have hmem (j : Fin (B.rows * B.cols)) :
        c'.mem ((c'.mem writeTable).toNat + j.val) = (B.words.get j).val := by
      rw [hb', Int.toNat_natCast]
      exact hm j
    refine (tableSwap p hpc' hs' hg'.1 hp' hmem).mono ?_
    rintro n c'' ⟨rfl, hp'', hg'', hd'', hc'', hr'', hkeep⟩
    refine ⟨by omega, hc''.trans hcur, hr''.trans hrec, hp'', hg'', ?_, hd'', ?_⟩
    · refine holdsRows_unchanged hr' (hkeep _ (by decide) (by decide) (by decide) (by decide)) ?_
      intro j hj
      have hh' : 132 ≤ eliminationStart x.n := by unfold eliminationStart; omega
      have hneq (a : ℕ) (ha : a < 132) : eliminationStart x.n + j ≠ a := by omega
      exact hkeep _ (hneq _ (by decide)) (hneq _ (by decide)) (hneq _ (by decide))
        (hneq _ (by decide))
    · exact (hkeep _ (by decide) (by decide) (by decide) (by decide)).trans hk'

private structure SelectState (x : Instance) (s : Schur x.t x.bc) (c : Config) : Prop where
  rows : HoldsRows x s.pivots c
  grid : HoldsGrid x s.table c
  tableRows : s.table.rows = x.t
  tableCols : s.table.cols = x.t
  prev : c.mem previousPivot = s.prev.val

private theorem diagonalRead :
    Placed listingProgram (Code.Elimination.selectRow eliminationAt)
      (Code.Elimination.gridRead pivot (reg pivotIndex) (inp 0) (reg pivotIndex)) :=
  subblock rfl (by intro i hi; change i < 3 at hi; interval_cases i <;> rfl)

private theorem afterAppend {x : Instance} {c c' : Config} (k : Fin x.t)
    (s : Schur x.t x.bc) (hs : EliminationState x c) (h : SelectState x s c)
    (ht : s.pivots.size < x.t) (hn : s.pivots.size < x.n)
    (hm : c'.mem = Function.update (Function.update (Function.update c.mem
        (eliminationStart x.n + s.pivots.size) k.val) rank (s.pivots.size + 1 : ℕ)) tableIndex 0) :
    HoldsRows x (s.pivots.push k) c' ∧ HoldsGrid x s.table c' ∧
    c'.mem previousPivot = s.prev.val ∧ c'.mem pivot = c.mem pivot ∧
    c'.mem pivotIndex = c.mem pivotIndex ∧ c'.mem tableIndex = 0 := by
  have hstart : 132 ≤ eliminationStart x.n := by unfold eliminationStart; omega
  have regDiff (a : ℕ) (ha : a < 132) : a ≠ eliminationStart x.n + s.pivots.size := by omega
  have keeps (a : ℕ) (hi : a ≠ tableIndex) (hr : a ≠ rank)
      (hp : a ≠ eliminationStart x.n + s.pivots.size) : c'.mem a = c.mem a := by
    rw [hm, Function.update_of_ne hi, Function.update_of_ne hr, Function.update_of_ne hp]
  refine ⟨?_, ?_, ?_, ?_, ?_, by rw [hm, Function.update_self]⟩
  · refine ⟨?_, ?_, ?_, ?_⟩
    · simp (disch := decide) [hm, Function.update_of_ne]
    · simpa using ht
    · simpa using hn
    · intro j
      have hj : j.val < s.pivots.size + 1 := by simpa using j.isLt
      have ht' : eliminationStart x.n + j.val ≠ tableIndex := by change _ ≠ 71; omega
      have hr' : eliminationStart x.n + j.val ≠ rank := by change _ ≠ 78; omega
      by_cases hh : j.val < s.pivots.size
      · rw [keeps _ ht' hr' (by omega)]
        simpa [Array.getElem_push, hh] using h.rows.2.2.2 ⟨j.val, hh⟩
      · have hj' : j.val = s.pivots.size := by omega
        rw [hm, Function.update_of_ne ht', Function.update_of_ne hr']
        simp [hj', Array.getElem_push]
  · refine ⟨?_, ?_⟩
    · have rk (a : ℕ) (ha : a < 132) (hi : a ≠ tableIndex) (hr : a ≠ rank) :
          c'.mem a = c.mem a := keeps a hi hr (regDiff a ha)
      simpa only [TableBases, rk readTable (by decide) (by decide) (by decide),
        rk writeTable (by decide) (by decide) (by decide),
        rk firstTableBase (by decide) (by decide) (by decide),
        rk secondTableBase (by decide) (by decide) (by decide)] using h.grid.1
    · intro j
      rw [keeps readTable (by decide) (by decide) (regDiff _ (by decide))]
      let a := (c.mem readTable).toNat + j.val
      have hl : firstTableStart x ≤ a := by
        obtain ⟨hb, _⟩ | ⟨hb, _⟩ := bases_values hs h.grid.1 <;>
          simp only [a, hb, Int.toNat_natCast, secondTableStart] <;> omega
      rw [keeps a (by change _ ≠ 71; dsimp [firstTableStart] at hl; omega)
        (by change _ ≠ 78; dsimp [firstTableStart] at hl; omega)
        (by dsimp [firstTableStart] at hl; omega)]
      exact h.grid.2 j
  · exact (keeps _ (by decide) (by decide) (regDiff _ (by decide))).trans h.prev
  · exact keeps _ (by decide) (by decide) (regDiff _ (by decide))
  · exact keeps _ (by decide) (by decide) (regDiff _ (by decide))

private theorem selectOne_wp {x : Instance} {c : Config} (s : Schur x.t x.bc) (k : Fin x.t)
    (hpc : c.pc = Code.Elimination.selectRow eliminationAt) (hs : EliminationState x c)
    (h : SelectState x s c) (hk : c.mem pivotIndex = k.val) :
    selWp x c fun steps c' =>
      steps ≤ 23 * (x.t * x.t) + 14 ∧ c'.current = c.current ∧ c'.records = c.records ∧
      match EliminationOption.selectOne x.n s k with
      | none => c'.pc = Code.Elimination.rejected eliminationAt
      | some s' =>
        c'.pc = Code.Elimination.nextSelection eliminationAt ∧ SelectState x s' c' ∧
        c'.mem pivotIndex = k.val := by
  let p := s.table.words.get ⟨k.val * s.table.cols + k.val,
    rowIndex_lt (by simp [h.tableRows]) (by simp [h.tableCols])⟩
  have hread : EliminationOption.read s.table k k = some p :=
    readWord _ _ _ (by simp [h.tableRows]) (by simp [h.tableCols])
  refine (withState (gridRead_wp k k s.table h.tableRows h.tableCols diagonalRead
    hpc hs h.grid hk hk
    (by decide) (by decide) (by decide) (by decide) (by decide))).bind ?_
  rintro n₁ c₁ ⟨⟨rfl, pc₁, hc₁, hr₁, hp, hf₁⟩, f₁⟩
  have hs₁ := keeps_eliminationState f₁ hs
  have hi₁ := (hf₁ pivotIndex (by decide) (by decide)).trans hk
  have hn (a : ℕ) (ha : 132 ≤ a) :
      c₁.mem a = c.mem a :=
    hf₁ a (by change a ≠ 79; omega) (by change a ≠ 80; omega)
  have hrows : HoldsRows x s.pivots c₁ := holdsRows_unchanged h.rows
    (hf₁ rank (by decide) (by decide))
    (fun i _ => hn _ (by unfold eliminationStart; omega))
  have hg₁ := holdsGrid_unchanged h.grid hs hn
    (hf₁ _ (by decide) (by decide)) (hf₁ _ (by decide) (by decide))
    (hf₁ _ (by decide) (by decide)) (hf₁ _ (by decide) (by decide))
  have hprev₁ := (hf₁ previousPivot (by decide) (by decide)).trans h.prev
  have hbase := hs₁.2.2.2.2.2.2.1
  unfold EliminationOption.selectOne
  rw [hread]
  simp only [bind, Option.bind_some]
  refine (withState (selectionGate p k s.pivots.size pc₁ hp hi₁ hrows.1 hbase hrows.2.1
    hrows.2.2.1)).bind ?_
  intro n₂ c₂ ⟨⟨hn₂, hc₂, hr₂, hf₂⟩, f₂⟩
  have hcur := hc₂.trans hc₁
  have hrec := hr₂.trans hr₁
  by_cases hneg : p.val < 0
  · simp only [ite_eq_left hneg] at hf₂ ⊢
    exact Wp.done ⟨by omega, hcur, hrec, hf₂.1⟩
  simp only [ite_eq_right hneg] at hf₂ ⊢
  by_cases hzero : p.val = 0
  · simp only [ite_eq_left hzero] at hf₂ ⊢
    obtain ⟨pc₂, hm₂⟩ := hf₂
    exact Wp.done ⟨by omega, hcur, hrec, pc₂, ⟨by simpa [HoldsRows, hm₂] using hrows,
      by simpa [HoldsGrid, TableBases, hm₂] using hg₁, h.tableRows, h.tableCols,
      by rw [hm₂]; exact hprev₁⟩, by rw [hm₂]; exact hi₁⟩
  simp only [ite_eq_right hzero] at hf₂ ⊢
  by_cases hrank : s.pivots.size < x.n ∧ s.pivots.size < x.t
  · simp only [ite_eq_left hrank] at hf₂ ⊢
    obtain ⟨pc₂, hm₂⟩ := hf₂
    obtain ⟨hrows₂, hg₂, hpast, hpiv, hidx, htable⟩ :=
      afterAppend k s hs₁ ⟨hrows, hg₁, h.tableRows, h.tableCols, hprev₁⟩ hrank.2 hrank.1 hm₂
    have hs₂ := keeps_eliminationState f₂ hs₁
    refine (gridUpdate s.table h.tableRows h.tableCols k p s.prev (s.pivots.push k)
      pc₂ hs₂ hg₂ hrows₂ htable (hidx.trans hi₁) (hpiv.trans hp) hpast).mono ?_
    intro steps c' ⟨ht, hcur', hrec', hf'⟩
    refine ⟨by omega, hcur'.trans hcur, hrec'.trans hrec, ?_⟩
    cases he : EliminationOption.grid x.t x.t (EliminationOption.update s.table k.val p s.prev) with
    | none => simpa [he, bind] using hf'
    | some B =>
      rw [he] at hf'
      obtain ⟨hpc', hg', hrows', hprev', hidx'⟩ := hf'
      obtain ⟨hbr, hbc⟩ := gridShape he
      exact ⟨hpc', ⟨hrows', hg', hbr, hbc, hprev'⟩, hidx'⟩
  · simp only [ite_eq_right hrank] at hf₂ ⊢
    exact Wp.done ⟨by omega, hcur, hrec, hf₂.1⟩

private theorem advance_keeps {x : Instance} {c c' : Config} {s : Schur x.t x.bc}
    (hs : EliminationState x c) (h : SelectState x s c) (z : ℤ)
    (hm : c'.mem = Function.update c.mem pivotIndex z) : SelectState x s c' := by
  have hreg (a : ℕ) (hne : a ≠ pivotIndex) : c'.mem a = c.mem a := by
    rw [hm, Function.update_of_ne hne]
  have hmem (a : ℕ) (ha : 132 ≤ a) : c'.mem a = c.mem a :=
    hreg a (by change a ≠ 61; omega)
  exact ⟨holdsRows_unchanged h.rows (hreg _ (by decide))
      (fun i _ => hmem _ (by unfold eliminationStart; omega)),
    holdsGrid_unchanged h.grid hs hmem (hreg _ (by decide)) (hreg _ (by decide))
      (hreg _ (by decide)) (hreg _ (by decide)),
    h.tableRows, h.tableCols, (hreg _ (by decide)).trans h.prev⟩

private theorem selectLoop {x : Instance} (i : ℕ) (hi : i ≤ x.t) (s : Schur x.t x.bc)
    (c : Config) (hpc : c.pc = if i < x.t then Code.Elimination.selectRow eliminationAt
      else Code.Elimination.checkRank eliminationAt)
    (hs : EliminationState x c) (h : SelectState x s c) (hidx : c.mem pivotIndex = i) :
    selWp x c fun steps c' =>
      steps ≤ (23 * (x.t * x.t) + 16) * (x.t - i) ∧
      c'.current = c.current ∧ c'.records = c.records ∧
      match ((List.finRange x.t).drop i).foldlM (EliminationOption.selectOne x.n) s with
      | none => c'.pc = Code.Elimination.rejected eliminationAt
      | some s' => c'.pc = Code.Elimination.checkRank eliminationAt ∧ SelectState x s' c' := by
  by_cases hlt : i < x.t
  · let k : Fin x.t := ⟨i, hlt⟩
    have hp : c.pc = Code.Elimination.selectRow eliminationAt := by simpa [hlt] using hpc
    have hlen : i < (List.finRange x.t).length := by simpa using hlt
    rw [List.drop_eq_getElem_cons hlen]
    simp only [List.getElem_finRange, List.foldlM_cons]
    change Wp _ _ _ _ c (fun steps c' => _ ∧ _ ∧ _ ∧ match
      (EliminationOption.selectOne x.n s k).bind
        (((List.finRange x.t).drop (i + 1)).foldlM (EliminationOption.selectOne x.n)) with
      | none => _ | some s' => _)
    refine (withState (selectOne_wp s k hp hs h hidx)).bind ?_
    intro n₁ c₁ ⟨⟨ht₁, hc₁, hr₁, hm₁⟩, hf₁⟩
    have hs₁ := keeps_eliminationState hf₁ hs
    cases he : EliminationOption.selectOne x.n s k with
    | none =>
      have hsmall : 1 ≤ x.t - i := by omega
      exact Wp.done ⟨by
        simp only [Nat.add_zero]
        exact ht₁.trans ((by omega : 23 * (x.t * x.t) + 14 ≤ 23 * (x.t * x.t) + 16).trans
          (by simpa using Nat.mul_le_mul_left (23 * (x.t * x.t) + 16) hsmall)),
        hc₁, hr₁, by simpa [he] using hm₁⟩
    | some z =>
      rw [he] at hm₁
      obtain ⟨pc₁, st₁, idx₁⟩ := hm₁
      refine (withState (advancePivot k pc₁ idx₁)).bind ?_
      rintro n₂ c₂ ⟨⟨rfl, hm₂, pc₂, hc₂, hr₂⟩, hf₂⟩
      have hs₂ := keeps_eliminationState hf₂ hs₁
      have st₂ := advance_keeps hs₁ st₁ (↑(i + 1 : ℕ)) hm₂
      have idx₂ : c₂.mem pivotIndex = (i + 1 : ℕ) := by rw [hm₂, Function.update_self]
      refine (selectLoop (i + 1) (by omega) z c₂ pc₂ hs₂ st₂ idx₂).mono ?_
      intro n₃ c₃ ⟨ht₃, hc₃, hr₃, hp₃⟩
      have hrem : x.t - i = (x.t - (i + 1)) + 1 := by omega
      refine ⟨?_, hc₃.trans (hc₂.trans hc₁), hr₃.trans (hr₂.trans hr₁), hp₃⟩
      rw [hrem, Nat.mul_succ]
      omega
  · have he : i = x.t := by omega
    have hp : c.pc = Code.Elimination.checkRank eliminationAt := by simpa [hlt] using hpc
    have hd : (List.finRange x.t).drop i = [] := List.drop_eq_nil_of_le (by simp [he])
    exact Wp.done ⟨Nat.zero_le _, rfl, rfl, by rw [hd]; exact ⟨hp, h⟩⟩
termination_by x.t - i
decreasing_by omega

private theorem selected {x : Instance} {c : Config}
    (hpc : c.pc = Code.Elimination.selectPivots eliminationAt) (hs : EliminationState x c) :
    selWp x c fun steps c' =>
      steps ≤ 80 * (x.t + 1) ^ 3 ∧ c'.current = c.current ∧ c'.records = c.records ∧
      match (optionElimination x).select with
      | none => c'.pc = fullSetupAt
      | some rows => c'.pc = Code.Elimination.checkRank eliminationAt ∧
        HoldsRows x rows c' ∧ TableBases c' := by
  have hcount : c.mem gramCells = (x.t * x.t : ℕ) := by exact_mod_cast hs.2.2.2.2.2.1
  refine (withState (startGramFill hpc hcount)).bind ?_
  rintro n₁ c₁ ⟨⟨rfl, hm₁, pc₁, hc₁, hr₁⟩, hf₁⟩
  have hs₁ := keeps_eliminationState hf₁ hs
  have hi₁ : c₁.mem tableIndex = 0 := by rw [hm₁, Function.update_self]
  have hpc₁ : c₁.pc = if 0 < x.t * x.t then Code.Elimination.readGramEntry eliminationAt
      else Code.Elimination.startSelection eliminationAt := by
    by_cases hz : x.t = 0
    · simpa [hz] using pc₁
    · have hpos : 0 < x.t * x.t := Nat.mul_pos (Nat.pos_of_ne_zero hz) (Nat.pos_of_ne_zero hz)
      simpa [hpos, hz] using pc₁
  refine (withState (gramFillLoop hpc₁ hi₁ hs₁)).bind ?_
  intro n₂ c₂ ⟨⟨ht₂, hc₂, hr₂, pc₂, hg₂⟩, hf₂⟩
  have hs₂ := keeps_eliminationState hf₂ hs₁
  refine (withState (startPivotLoop pc₂ hs₂)).bind ?_
  rintro n₃ c₃ ⟨⟨rfl, pc₃, hrow, hbase, hread, hprev, hidx, hmem, hc₃, hr₃⟩, hf₃⟩
  have hs₃ := keeps_eliminationState hf₃ hs₂
  let s : Schur x.t x.bc := ⟨gramGrid x, Word.one x.bc, #[]⟩
  have hspos : (s.table.rows * s.table.cols) = x.t * x.t := rfl
  have htable : HoldsGrid x s.table c₃ := by
    refine ⟨hbase, ?_⟩
    intro j
    have hh : c₃.mem readTable = (firstTableStart x : ℕ) := by
      have hb := hs₃.2.2.2.2.2.2.2.1
      rw [hread, hb]
      push_cast
      rfl
    rw [hh, Int.toNat_natCast, hmem _ (by unfold firstTableStart eliminationStart; omega)]
    change c₂.mem (firstTableStart x + j.val) = ((Vector.ofFn (gramCell x))[j.val]).val
    rw [Vector.getElem_ofFn]
    exact hg₂ j
  have hz (a : ℕ) : a = 0 ∨ 0 < a := by omega
  have pc₀ : c₃.pc = if 0 < x.t then Code.Elimination.selectRow eliminationAt
      else Code.Elimination.checkRank eliminationAt := by
    obtain hh | hh := hz x.t
    · simpa [hh] using pc₃
    · simpa [hh, Nat.ne_of_gt hh] using pc₃
  have st : SelectState x s c₃ := ⟨hrow, htable, rfl, rfl, hprev⟩
  change Wp _ _ _ _ c₃ (fun n c' => _ ∧ _ ∧ _ ∧ match
    EliminationOption.select x.n x.bc x.G with | none => _ | some rows => _)
  unfold EliminationOption.select
  rw [gramGrid_eq x]
  simp only [bind, Option.bind_some]
  refine (selectLoop 0 (Nat.zero_le _) s c₃ pc₀ hs₃ st hidx).bind ?_
  intro n₄ c₄ ⟨ht₄, hc₄, hr₄, hpost⟩
  have hm : 2 + n₂ + 6 + n₄ + 1 ≤ 80 * (x.t + 1) ^ 3 := by
    simp only [Nat.sub_zero] at ht₄
    nlinarith only [ht₂, ht₄, Nat.zero_le x.t, Nat.zero_le (x.t ^ 2), Nat.zero_le (x.t ^ 3)]
  cases hfold : (List.finRange x.t).foldlM (EliminationOption.selectOne x.n) s with
  | none =>
    have hp₄ : c₄.pc = Code.Elimination.rejected eliminationAt := by simpa [hfold] using hpost
    refine (rejectionJump hp₄).mono ?_
    rintro n₅ c₅ ⟨rfl, hp₅, _, hr₅, hc₅⟩
    exact ⟨by omega, hc₅.trans (hc₄.trans (hc₃.trans (hc₂.trans hc₁))),
      hr₅.trans (hr₄.trans (hr₃.trans (hr₂.trans hr₁))), hp₅⟩
  | some z =>
    have hh : c₄.pc = Code.Elimination.checkRank eliminationAt ∧ SelectState x z c₄ := by
      simpa [hfold] using hpost
    exact Wp.done ⟨by omega, hc₄.trans (hc₃.trans (hc₂.trans hc₁)),
      hr₄.trans (hr₃.trans (hr₂.trans hr₁)), hh.1, hh.2.rows, hh.2.grid.1⟩

end SelectionProof

/-- If pivot selection succeeds, the machine reaches the rank check with the rows
selected by the fraction-free Schur updates. If selection fails, it jumps to full setup. -/
theorem selection (x : Instance) : SelectionContract x (optionElimination x) := by
  intro c hpc hs hspace
  obtain ⟨steps, c', hrun, hsteps, hcurrent, hrecords, hpost⟩ := SelectionProof.selected hpc hs
  have hlast := hrun.agrees steps le_rfl
  rw [hrun.iterate] at hlast
  refine ⟨steps, c', ⟨hrun.iterate, hrun.defined, hrun.cost_sum.trans
    (SelectionProof.selectionTime x hsteps), ?_⟩, SelectionProof.keeps_eliminationState hlast hs,
    SelectionProof.keeps_eliminationSpace hlast hspace, hcurrent, hrecords, ?_⟩
  · intro j hj
    exact eliminationSpace_le
      (SelectionProof.keeps_eliminationSpace (hrun.agrees j hj) hspace)
  · cases h : (optionElimination x).select <;> simpa [h] using hpost

end HadamardCount.Listing.Machine
