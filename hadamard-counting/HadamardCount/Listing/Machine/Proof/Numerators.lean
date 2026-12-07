/-
Copyright (c) 2026 Benedek Blackthorn. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HadamardCount.Listing.Machine.Contracts
public import HadamardCount.Listing.Machine.Proof.ProposalGrid
import HadamardCount.Listing.Machine.Proof.EliminationSetup
import HadamardCount.Listing.Machine.Input
import HadamardCount.Listing.Machine.Tactic

/-!
# The denominator and numerators

For each original row and pivot, the machine copies the corresponding entry of the
reduced augmented grid to the coefficient block of the pivot plan.
-/

public section

namespace HadamardCount.Listing.Machine

open Code Code.Reg PlanFill

local macro "fill_norm" "[" ss:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| norm [$ss,*, Nat.cast_ofNat, zero_add, workX, firstTableBase, secondTableBase,
    rank, augmentedColumns, tableCells, tableIndex, tableRow, tableColumn, gramRow,
    gramColumn, workZ, pivotRowsBase, readTable, writeTable, previousPivot, workA,
    tableOffset, denominator, coefficientsBase, positiveCap, negativeCap])

local macro "fill_fit" "[" ss:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| fits [$ss,*, Config.write, zero_add, workX, firstTableBase, secondTableBase,
    rank, augmentedColumns, tableCells, tableIndex, tableRow, tableColumn, gramRow,
    gramColumn, workZ, pivotRowsBase, readTable, writeTable, previousPivot, workA,
    tableOffset, denominator, coefficientsBase, positiveCap, negativeCap])

local macro "fill_write" n:num "[" ss:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| (
    first
    | (refine Wp.compute (fetch_elimination (i := $n) rfl) rfl ?_ (register_mem _ (by decide)) ?_
       ; fill_fit [$ss,*])
    | (refine Wp.assign (fetch_elimination (i := $n) rfl) ?_ (register_mem _ (by decide)) ?_
       ; fill_fit [$ss,*])
    try fill_norm [$ss,*]))

private def coefficientOffset (x : Instance) (rows : Array (Fin x.t))
    (Y : Listing.Elimination.Grid x.t x.bc)
    (hrow : Y.rows = rows.size) (hcol : Y.cols = rows.size + x.t)
    (k : Fin (x.t * rows.size)) : Fin (Y.rows * Y.cols) :=
  ⟨(k.val % rows.size)*Y.cols + (rows.size+k.val/rows.size), by
    obtain ⟨hi, ha⟩ := indices_lt k.isLt
    exact rowIndex_lt (by omega) (by omega)⟩

private def coefficientWord (x : Instance) (rows : Array (Fin x.t))
    (Y : Listing.Elimination.Grid x.t x.bc) (hrow : Y.rows = rows.size)
    (hcol : Y.cols = rows.size+x.t) (k : Fin (x.t*rows.size)) :
    Listing.Elimination.Word x.bc :=
  Y.words.get (coefficientOffset x rows Y hrow hcol k)

private def coefficientPlan (x : Instance) (rows : Array (Fin x.t))
    (Y : Listing.Elimination.Grid x.t x.bc) (d : Listing.Elimination.Word x.bc)
    (hsize : rows.size ≤ x.t) (hrow : Y.rows = rows.size)
    (hcol : Y.cols = rows.size+x.t) : Listing.Elimination.BareissRun x.t x.bc :=
  ⟨rows, hsize, d, Vector.ofFn (coefficientWord x rows Y hrow hcol)⟩

private theorem numerators_value (x : Instance) (rows : Array (Fin x.t))
    (Y : Listing.Elimination.Grid x.t x.bc) (d : Listing.Elimination.Word x.bc)
    (hsize : rows.size ≤ x.t) (hrow : Y.rows = rows.size) (hcol : Y.cols = rows.size+x.t) :
    (optionElimination x).numerators rows Y d =
      some (coefficientPlan x rows Y d hsize hrow hcol) := by
  simp only [optionElimination, EliminationOption.numerators, hsize, dite_true]
  have h (k : Fin (x.t*rows.size)) :
      EliminationOption.read Y (k.val % rows.size) (rows.size+k.val/rows.size) =
        some (coefficientWord x rows Y hrow hcol k) := by
    obtain ⟨hi, ha⟩ := indices_lt k.isLt
    have ha' : k.val%rows.size < Y.rows := by omega
    have hi' : rows.size+k.val/rows.size < Y.cols := by omega
    simp [EliminationOption.read, ha', hi', rowIndex_lt ha' hi', coefficientWord, coefficientOffset]
  simp_rw [h, vector_eq]
  rfl

private structure CoefficientCopy (x : Instance) (rows : Array (Fin x.t))
    (Y : Listing.Elimination.Grid x.t x.bc) (den : ℤ) (base : ℕ) (c : Config)
    : Prop extends Fixed x rows c where
  grid : HoldsGrid x Y c
  buffer : c.mem readTable = base
  columns : c.mem augmentedColumns = Y.cols
  count : c.mem tableCells = x.t * rows.size
  denominatorHeld : c.mem denominator = den

private theorem coefficient_cell (x : Instance) (rows : Array (Fin x.t))
    (Y : Listing.Elimination.Grid x.t x.bc) (den : ℤ) (base : ℕ)
    (hrow : Y.rows = rows.size) (hcol : Y.cols = rows.size+x.t)
    (k : Fin (x.t*rows.size)) (c : Config) (h : CoefficientCopy x rows Y den base c)
    (hp : c.pc = Elimination.readCoefficient eliminationAt) (hk : c.mem tableIndex = k.val) :
    Run x c fun time d =>
      time ≤ 9 ∧ CoefficientCopy x rows Y den base d ∧
      d.pc = (if k.val + 1 = x.t*rows.size then Elimination.checkDenominator eliminationAt
        else Elimination.readCoefficient eliminationAt) ∧
      d.mem tableIndex = k.val + 1 ∧
      d.mem (coefficientArrayStart x+k.val) = (coefficientWord x rows Y hrow hcol k).val ∧
      (∀ l < k.val, d.mem (coefficientArrayStart x+l) = c.mem (coefficientArrayStart x+l)) ∧
      d.current = c.current ∧ d.records = c.records := by
  let r := rows.size
  let count := x.t*r
  let i := k.val/r
  let a := k.val%r
  let off := coefficientOffset x rows Y hrow hcol k
  let v := coefficientWord x rows Y hrow hcol k
  have hkl : k.val < count := k.isLt
  have ⟨hi, ha⟩ : i < x.t ∧ a < r := indices_lt k.isLt
  have hr : 0 < r := by omega
  have hrt : r ≤ x.t := h.rowsHeld.2.1
  have hrank : c.mem rank = (r : ℤ) := h.rowsHeld.1
  have hbase : c.mem readTable = (base : ℤ) := h.buffer
  have hcoef : c.mem coefficientsBase = (coefficientArrayStart x : ℤ) := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, hh, _⟩ := h.state
    exact hh
  have hcols : c.mem augmentedColumns = Y.cols := h.columns
  have hct : c.mem tableCells = (count : ℤ) := h.count
  have hcells : Y.rows*Y.cols ≤ 2*x.t*x.t := by simpa using Y.cells
  have hoff : off.val < Y.rows*Y.cols := off.isLt
  have hn := basic_bounds x
  have hV := candidate_le_cap x
  have hcmax : count ≤ x.t*x.t := Nat.mul_le_mul_left _ hrt
  have ⟨hblo,hbhi⟩ := h.toFixed.ranges hbase
  have hcoeflo : eliminationStart x.n + x.t + 4*x.t*x.t ≤ coefficientArrayStart x := by
    change _ ≤ eliminationStart x.n + 2*x.t + 4*x.t*x.t
    omega
  have hcoefhi : candidateStart x.t x.n = coefficientArrayStart x + x.t*x.t := by
    unfold candidateStart coefficientArrayStart
    ring
  have hloe : eliminationStart x.n ≤ coefficientArrayStart x+k.val := by omega
  have haddr : coefficientArrayStart x+k.val < candidateStart x.t x.n := by omega
  have hreg : 104 ≤ coefficientArrayStart x+k.val := by unfold eliminationStart at hloe; omega
  have hcoefbound : coefficientArrayStart x ≤ coefficientCap x := by omega
  have hb104 : 104 ≤ base := by unfold eliminationStart at hblo; omega
  have hcountV : count ≤ coefficientCap x := by omega
  have hidxV : k.val+1 ≤ coefficientCap x := by omega
  have hload : c.mem (base+off.val) = v.val := by
    have q := h.grid.2 off
    rwa [hbase, Int.toNat_natCast] at q
  have hw : -(coefficientCap x : ℤ) ≤ v.val ∧ v.val ≤ (coefficientCap x : ℤ) := word_range v
  have hmul : a*Y.cols ≤ off.val := by
    exact Nat.le_add_right _ _
  have hoffeq : off.val = a*Y.cols + (r+i) := rfl
  have hbound : r+i ≤ 2*x.t := by omega
  have hloadaddr : base+off.val ≤ candidateStart x.t x.n := by omega
  have hlabel : Elimination.readCoefficient (FirstSetup.code 0 0).length ≤ coefficientCap x :=
    (show Elimination.readCoefficient eliminationAt ≤ 512 by decide).trans hn.1
  have hlabelAt : Elimination.readCoefficient eliminationAt ≤ coefficientCap x := hlabel
  have hpiv (j : ℕ) (hj : j < rows.size) :
      eliminationStart x.n+j < coefficientArrayStart x+k.val := by omega
  have htab (j : ℕ) (hj : j < Y.rows*Y.cols) : base+j < coefficientArrayStart x+k.val := by omega
  have hf : listingProgram[c.pc]? = eliminationBlock[157]? := by
    rw [hp]; exact elimination_placed _ (by rw [eliminationBlock_length]; decide)
  refine fillIndices x (columns := rank) (column := workA) hk hrank hr
    (by omega) (hrt.trans hn.2.1) (by decide) (by decide) (by decide)
    (register_mem x (by decide)) (hf.trans rfl) ?_ ?_
  · rw [hp]
    exact fetch_elimination (i := 158) rfl
  · rw [hp]
    change Run x { ((c.write tableRow (i : ℤ)).write workA (a : ℤ)) with
      pc := eliminationAt + 159 } _
    fill_write 159 [hrank, ← Nat.cast_add]
    fill_write 160 [hcols, ← Nat.cast_mul]
    fill_write 161 [← Nat.cast_add, ← hoffeq]
    refine Wp.load (a := base+off.val) (fetch_elimination (i := 162) rfl) ?_ ?_
      (register_mem x (by decide)) ?_
    · fill_norm [hbase, Nat.cast_add]
    · fill_fit [hbase, hload]
    · fill_norm [hload]
      refine storeFill x (baseReg := coefficientsBase) (valueReg := workX) (v := v.val)
        (entry := Elimination.readCoefficient eliminationAt)
        (by fill_norm [hcoef]) (by fill_norm [hk]) (by fill_norm [hload]) (by fill_norm [hct])
        hkl hcountV (by omega) hlabelAt hw (by decide) (by decide)
        (array_mem x ⟨hloe,haddr⟩) hreg (fetch_elimination (i := 163) rfl)
        (fetch_elimination (i := 164) rfl) (fetch_elimination (i := 165) rfl) ?_
      apply Wp.done
      refine ⟨by decide, ⟨h.toFixed.keep ?_ ?_, ⟨?_, ?_⟩, ?_, ?_, ?_, ?_⟩,
        rfl, ?_, ?_, ?_, rfl, rfl⟩
      · intro j hj
        fill_norm [Config.write]
      · intro j hj
        have := hpiv j hj
        have : 104 ≤ eliminationStart x.n+j := by unfold eliminationStart; omega
        fill_norm [Config.write]
      · fill_norm [TableBases]
        exact h.tables
      · intro j
        have htab' := htab j.val j.isLt
        have hj : 104 ≤ base+j.val := by unfold eliminationStart at hblo; omega
        have hv := h.grid.2 j
        rw [hbase, Int.toNat_natCast] at hv
        fill_norm [hbase, Int.toNat_natCast, hv]
      · fill_norm [hbase]
      · fill_norm [hcols]
      · fill_norm [hct, count, r, Nat.cast_mul]
      · fill_norm [h.denominatorHeld]
      · fill_norm [Nat.cast_add, Nat.cast_one]
      · fill_norm [hload, v]
      · intro j hj
        have : 104 ≤ coefficientArrayStart x+j := by
          unfold coefficientArrayStart eliminationStart; omega
        fill_norm [Config.write]

/-- The coefficient copy puts the denominator and numerators in plan order. -/
theorem numerators_contract (x : Instance) : NumeratorsContract x (optionElimination x) := by
  intro c rows Y den hp hs hm hr hg hrow hcol hwidth hden
  let r := rows.size
  let count := x.t*r
  let A := coefficientPlan x rows Y den hr.2.1 hrow hcol
  have hvalue := numerators_value x rows Y den hr.2.1 hrow hcol
  change (optionElimination x).numerators rows Y den = some A at hvalue
  rw [hvalue]
  have hfixed : Fixed x rows c := ⟨hs, hr, hg.1⟩
  let base := (c.mem readTable).toNat
  have hbase : c.mem readTable = base := hfixed.readTable_toNat
  have hrank : c.mem rank = (r : ℤ) := hr.1
  have hrt : r ≤ x.t := hr.2.1
  have hcount := Nat.mul_le_mul_left x.t hrt
  have hbounds := basic_bounds x
  have hV := candidate_le_cap x
  have hd : -(coefficientCap x : ℤ) ≤ den.val ∧ den.val ≤ (coefficientCap x : ℤ) := word_range den
  have hlabel : Elimination.checkDenominator (FirstSetup.code 0 0).length ≤ coefficientCap x :=
    (show Elimination.checkDenominator eliminationAt ≤ 512 by decide).trans hbounds.1
  have hlabelAt : Elimination.checkDenominator eliminationAt ≤ coefficientCap x := hlabel
  have hprefix : Run x c fun steps d =>
      steps ≤ 4 ∧ CoefficientCopy x rows Y den.val base d ∧
      d.pc = (if count = 0 then Elimination.checkDenominator eliminationAt else
        Elimination.readCoefficient eliminationAt) ∧
      d.mem tableIndex = 0 ∧ d.current = c.current ∧ d.records = c.records := by
    have hf : listingProgram[c.pc]? = eliminationBlock[153]? := by
      rw [hp]; exact elimination_placed _ (by rw [eliminationBlock_length]; decide)
    refine Wp.assign (hf.trans rfl) ?_ (register_mem x (by decide)) ?_
    · fill_fit [hden]
    · fill_norm [hp]
      fill_write 154 [inputArray_height, hrank, ← Nat.cast_mul]
      refine startFill x (count := count) (exit := Elimination.checkDenominator eliminationAt)
        (by fill_norm [hrank, inputArray_height, ← Nat.cast_mul, count]) (by omega) hlabelAt
        (fetch_elimination (i := 155) rfl) (fetch_elimination (i := 156) rfl) ?_
      apply Wp.done
      refine ⟨by decide, ⟨hfixed.keep ?_ ?_, ⟨?_, ?_⟩, ?_, ?_, ?_, ?_⟩, rfl, rfl, rfl, rfl⟩
      · intro j hj
        fill_norm [Config.write]
      · intro j hj
        have : 104 ≤ eliminationStart x.n+j := by unfold eliminationStart; omega
        fill_norm [Config.write]
      · fill_norm [TableBases]
        exact hg.1
      · intro j
        have ⟨hb,_⟩ := hfixed.ranges hbase
        have : 104 ≤ base+j.val := by unfold eliminationStart at hb; omega
        have hv := hg.2 j
        rw [hbase, Int.toNat_natCast] at hv
        fill_norm [hbase, Int.toNat_natCast, hv]
      · fill_norm [hbase]
      · fill_norm [hwidth]
      · fill_norm [hrank, inputArray_height, Nat.cast_mul, r]
      · fill_norm [hden]
  suffices hrun : Run x c fun steps d =>
      steps ≤ 6+28*x.t*x.t ∧ CoefficientCopy x rows Y den.val base d ∧
      d.pc = Elimination.checkDenominator eliminationAt ∧
      (∀ k : Fin count,
        d.mem (coefficientArrayStart x+k.val) = (coefficientWord x rows Y hrow hcol k).val) ∧
      d.current = c.current ∧ d.records = c.records by
    obtain ⟨k, d, hrun, hspace, hd, hpc, hf, hcur, hrec⟩ := PlanFill.segment hm hrun
    refine ⟨k, d, hrun, hd.state, hspace, hcur, hrec, hpc, hd.rowsHeld, ?_⟩
    obtain ⟨_, _, _, _, _, _, hpiv, _, _, _, hcoef, _⟩ := hd.state
    change d.mem rank = (r : ℤ) ∧ d.mem denominator = den.val ∧
      0 ≤ d.mem pivotRowsBase ∧ 0 ≤ d.mem coefficientsBase ∧
      (∀ j : Fin r, d.mem ((d.mem pivotRowsBase).toNat + j.val) = A.plan.row j) ∧
      ∀ (i : Fin x.t) (a : Fin r),
        d.mem ((d.mem coefficientsBase).toNat + r*i.val+a.val) = A.plan.coeff i a
    refine ⟨hd.rowsHeld.1, hd.denominatorHeld, by rw [hpiv]; positivity,
      by rw [hcoef]; positivity, ?_, ?_⟩
    · intro j
      rw [hpiv, Int.toNat_natCast]
      exact hd.rowsHeld.2.2.2 j
    · intro i a
      have hc : d.mem coefficientsBase = (coefficientArrayStart x : ℤ) := hcoef
      rw [hc, Int.toNat_natCast]
      let j : Fin count := finProdFinEquiv (i,a)
      have he : j.val = r*i.val+a.val := by
        change a.val+r*i.val = _
        omega
      rw [Nat.add_assoc, ← he]
      change d.mem (coefficientArrayStart x + j.val) =
        ((Vector.ofFn (coefficientWord x rows Y hrow hcol)).get j).val
      simpa [Vector.get, Fin.cast] using hf j
  refine (fill x (rate := 9) (v := fun k => (coefficientWord x rows Y hrow hcol k).val)
    (coefficient_cell x rows Y den.val base hrow hcol) hprefix).mono ?_
  intro steps e ⟨hsteps, he, hpc, hf, hcur, hrec⟩
  change steps ≤ 4 + 9 * count at hsteps
  have hb : 9*count ≤ 28*x.t*x.t := calc
    _ ≤ 9*(x.t*x.t) := Nat.mul_le_mul_left _ hcount
    _ ≤ 28*(x.t*x.t) := Nat.mul_le_mul_right _ (by decide)
    _ = _ := Nat.mul_assoc .. |>.symm
  exact ⟨by omega, he, hpc, hf, hcur, hrec⟩

end HadamardCount.Listing.Machine
