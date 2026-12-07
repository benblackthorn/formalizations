/-
Copyright (c) 2026 Benedek Blackthorn. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HadamardCount.Listing.Machine.Contracts
import HadamardCount.Listing.Machine.Proof.EliminationSetup
import HadamardCount.Listing.Machine.Input
import HadamardCount.Listing.Machine.Tactic

/-!
# The augmented grid

The machine writes the pivot columns and the original columns of each selected row
in row order. The array-fill lemmas give bit-time and peak-space bounds for short fills.
-/

public section

namespace HadamardCount.Listing.Machine

open Code Code.Reg

namespace PlanFill


/-- Weakest-precondition execution predicate for filling the augmented elimination grid. -/
abbrev Run (x : Instance) (c : Config) (Q : ℕ → Config → Prop) : Prop :=
  Wp listingProgram x.input (coefficientCap x) (Phase.elimination.cells x.t x.n) c Q

theorem candidate_le_cap (x : Instance) : candidateStart x.t x.n ≤ coefficientCap x := by
  let s := x.t + x.n + 2
  have hs : 2 ≤ s := by dsimp [s]; omega
  have ht : x.t ≤ s := by dsimp [s]; omega
  have hn : x.n ≤ s := by dsimp [s]; omega
  have hb : 10 + 2*s ≤ x.bc := by
    change _ ≤ 4*s*(x.b+x.t+2)+4
    have := Nat.mul_le_mul_left (4*s) (show 2 ≤ x.b+x.t+2 by omega)
    rw [Nat.mul_add] at this
    nlinarith
  calc
    candidateStart x.t x.n ≤ 1024 * s ^ 2 := by
      have ht2 := Nat.mul_le_mul ht ht
      have hn2 := Nat.mul_le_mul hn hn
      unfold candidateStart eliminationStart
      nlinarith
    _ ≤ 1024 * (2^s)^2 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_of_lt Nat.lt_two_pow_self) _)
    _ = 2^(10+2*s) := by rw [pow_add 2 10, Nat.mul_comm 2 s, pow_mul]; rfl
    _ ≤ coefficientCap x := Nat.pow_le_pow_right (by decide) hb

theorem word_range {b : ℕ} (w : Listing.Elimination.Word b) :
    -((2^b : ℕ) : ℤ) ≤ w.val ∧ w.val ≤ ((2^b : ℕ) : ℤ) := by
  have := w.property
  omega

theorem indices_lt {r s k : ℕ} (hk : k < r*s) : k/s < r ∧ k%s < s := by
  have hs : 0 < s := by by_contra! h; simp [Nat.le_zero.mp h] at hk
  exact ⟨(Nat.div_lt_iff_lt_mul hs).2 hk, Nat.mod_lt _ hs⟩

theorem vector_eq {α : Type} {n : ℕ} (f : Fin n → α) :
    Vector.ofFnM (m := Option) (fun i => some (f i)) = some (Vector.ofFn f) := by
  induction n with
  | zero => simp [Vector.ofFnM_zero]
  | succ n ih =>
    rw [Vector.ofFnM_succ, ih]
    simp [Vector.ofFn_succ]
    rfl

/-- One iteration writes a cell and advances to the next cell or exits. -/
@[expose]
def CellStep (x : Instance) (base count entry exit rate : ℕ)
    (ready : Config → Prop) (v : Fin count → ℤ) : Prop :=
  ∀ (k : Fin count) c, ready c → c.pc = entry → c.mem tableIndex = k.val →
    Run x c fun time d =>
      time ≤ rate ∧ ready d ∧ d.pc = (if k.val + 1 = count then exit else entry) ∧
      d.mem tableIndex = k.val + 1 ∧ d.mem (base + k.val) = v k ∧
      (∀ l < k.val, d.mem (base + l) = c.mem (base + l)) ∧
      d.current = c.current ∧ d.records = c.records

/-- Fill the suffix of an array, one cell per iteration. -/
theorem loop (x : Instance) {base count entry exit rate : ℕ}
    {ready : Config → Prop} {v : Fin count → ℤ}
    (body : CellStep x base count entry exit rate ready v)
    (k : Fin count) (c : Config) (hr : ready c) (hp : c.pc = entry)
    (hi : c.mem tableIndex = k.val)
    (hf : ∀ l : Fin count, l.val < k.val → c.mem (base + l.val) = v l) :
    Run x c fun time d => time ≤ rate*(count-k.val) ∧ ready d ∧ d.pc = exit ∧
      (∀ l : Fin count, d.mem (base + l.val) = v l) ∧
      d.current = c.current ∧ d.records = c.records := by
  refine (body k c hr hp hi).bind ?_
  intro time d ⟨ht, hd, hpc, hidx, hval, hkeep, hc, hrec⟩
  have hfill (l : Fin count) (hl : l.val < k.val + 1) : d.mem (base + l.val) = v l := by
    by_cases h : l.val < k.val
    · rw [hkeep _ h, hf l h]
    · have : l = k := Fin.ext (by omega)
      subst l
      exact hval
  by_cases hlast : k.val + 1 = count
  · apply Wp.done
    have : count - k.val = 1 := by omega
    exact ⟨by simpa [this] using ht, hd, by simpa [hlast] using hpc,
      fun l => hfill l (by rw [hlast]; exact l.isLt), hc, hrec⟩
  · let nextIndex : Fin count := ⟨k.val + 1, by omega⟩
    have hp' : d.pc = entry := by simpa [hlast] using hpc
    refine (loop x body nextIndex d hd hp' (by exact_mod_cast hidx) hfill).mono ?_
    intro time' d' ⟨ht', hd', hp', hf', hc', hrec'⟩
    have hcount : count - k.val = (count - nextIndex.val) + 1 := by
      dsimp [nextIndex]
      omega
    exact ⟨by rw [hcount, Nat.mul_add, Nat.mul_one]; omega, hd', hp', hf',
      hc'.trans hc, hrec'.trans hrec⟩
termination_by count - k.val
decreasing_by omega

/-- Fill the whole array, including an array of length zero. -/
theorem fill (x : Instance) {base count entry exit rate setup : ℕ}
    {ready : Config → Prop} {v : Fin count → ℤ} {c : Config}
    (body : CellStep x base count entry exit rate ready v)
    (start : Run x c fun time d => time ≤ setup ∧ ready d ∧
      d.pc = (if count = 0 then exit else entry) ∧ d.mem tableIndex = 0 ∧
      d.current = c.current ∧ d.records = c.records) :
    Run x c fun time d => time ≤ setup + rate*count ∧ ready d ∧ d.pc = exit ∧
      (∀ l : Fin count, d.mem (base + l.val) = v l) ∧
      d.current = c.current ∧ d.records = c.records := by
  refine start.bind ?_
  intro time d ⟨ht, hd, hpc, hi, hc, hrec⟩
  by_cases hz : count = 0
  · apply Wp.done
    exact ⟨by omega, hd, by simpa [hz] using hpc,
      fun l => False.elim (by have := l.isLt; omega), hc, hrec⟩
  · let k : Fin count := ⟨0, Nat.pos_of_ne_zero hz⟩
    refine (loop x body k d hd (by simpa [hz] using hpc) hi
      (fun l hl => (Nat.not_lt_zero l.val hl).elim)).mono ?_
    intro time' d' ⟨ht', hd', hpc', hf', hc', hrec'⟩
    change time' ≤ rate * (count - 0) at ht'
    rw [Nat.sub_zero] at ht'
    exact ⟨by omega, hd', hpc', hf', hc'.trans hc, hrec'.trans hrec⟩

private theorem width_le (x : Instance) :
    bits (coefficientCap x : ℤ) + 1 ≤ Listing.Elimination.wordBits x.t x.n x.b + 1 := by
  simp only [bits, Int.natAbs_natCast, coefficientCap, Nat.size_pow]
  unfold Listing.Elimination.wordBits Instance.bc
  omega

private theorem time_le (x : Instance) {k : ℕ} (hk : k ≤ 6 + 28*x.t*x.t) :
    k * (bits (coefficientCap x : ℤ) + 1)^2 ≤ eliminationCost x := by
  let s := x.t+x.n+x.b+2
  let q := Listing.Elimination.quota x.t x.n x.b
  have hs : 2 ≤ s := by dsimp [s]; omega
  have ht : x.t ≤ s := by dsimp [s]; omega
  have hb : x.bc + 2 ≤ 8*s^2 := by
    have h := Nat.mul_le_mul
      (show x.t+x.n+2 ≤ s by dsimp [s]; omega)
      (show x.b+x.t+2 ≤ s by dsimp [s]; omega)
    have hs2 := Nat.mul_le_mul hs hs
    change 4*(x.t+x.n+2)*(x.b+x.t+2)+4+2 ≤ _
    nlinarith
  have hk' : k ≤ 32*s^2 := by
    have := Nat.mul_le_mul ht ht
    have := Nat.mul_le_mul hs hs
    nlinarith
  have hq : 64*s^4 ≤ q := by
    change _ ≤ 64*s^8
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (show 0 < s by omega) (by decide))
  have hlarge : 12288*s^6 ≤ q^2 := by
    have hs2 := Nat.mul_le_mul hs hs
    calc
      12288*s^6 ≤ 4096*s^6*s^2 := by
        calc
          12288*s^6 ≤ 4096*s^6*4 := by omega
          _ ≤ 4096*s^6*s^2 := Nat.mul_le_mul_left _ (by simpa [pow_two] using hs2)
      _ = (64*s^4)^2 := by ring
      _ ≤ q^2 := Nat.pow_le_pow_left hq _
  have hcost : q^2 ≤ x.elimination.bitTime := by
    have h := eliminationFuel_spent x.n x.b x.G (quota_ge_three x)
    change q^2 ≤ Listing.Elimination.setup x.t x.n x.b +
      (q - _)*Listing.Elimination.wordCharge x.t x.n x.b
    have hqw : q ≤ Listing.Elimination.wordBits x.t x.n x.b + 1 := by
      unfold Listing.Elimination.wordBits
      dsimp [q]
      omega
    simpa only [one_mul, q, Instance.b, Listing.Elimination.wordCharge] using
      (Nat.mul_le_mul h (Nat.pow_le_pow_left hqw 2)).trans (Nat.le_add_left ..)
  apply (Nat.le_div_iff_mul_le (by decide : 0 < 6)).2
  have hbits : bits (coefficientCap x : ℤ) + 1 = x.bc + 2 := by
    simp [bits, coefficientCap, Nat.size_pow]
  rw [hbits, Nat.mul_comm _ 6, ← Nat.mul_assoc]
  calc
    6*k*(x.bc+2)^2 ≤ 6*(32*s^2)*(8*s^2)^2 :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ hk') (Nat.pow_le_pow_left hb _)
    _ = 12288*s^6 := by ring
    _ ≤ x.elimination.bitTime := hlarge.trans hcost

private theorem space_of_agrees {x : Instance} {c d : Config}
    (hc : EliminationSpace x c)
    (h : Agrees (Phase.elimination.cells x.t x.n) (coefficientCap x) c d) :
    EliminationSpace x d := by
  let A := Phase.elimination.cells x.t x.n
  change space x.input x.size {d with written := d.written \ A} ≤ x.setup.space ∧ _
  have hsame : d.written \ A = c.written \ A := by
    ext a
    simp only [Finset.mem_sdiff]
    rcases h a with ⟨_, hw⟩ | ⟨ha, _, _⟩
    · rw [hw]
    · simp [A, ha]
  constructor
  · rw [hsame]
    convert hc.1 using 1
    unfold space
    apply congrArg (_ + ·)
    apply Finset.sum_congr rfl
    intro a ha
    have hn := (Finset.mem_sdiff.mp ha).2
    rcases h a with ⟨hm, _⟩ | ⟨hm, _, _⟩
    · rw [hm]
    · exact (hn hm).elim
  · intro a ha
    rcases h a with ⟨hm, hw⟩ | ⟨_, _, hb⟩
    · rw [hm]
      exact hc.2 a (Finset.mem_inter.mpr
        ⟨hw.mp (Finset.mem_inter.mp ha).1, (Finset.mem_inter.mp ha).2⟩)
    · exact (Nat.add_le_add_right (bits_le_of_mem hb) _).trans (width_le x)

/-- Convert a short array fill into its bit-time and peak-space segment. -/
theorem segment {x : Instance} {c : Config} {Q : Config → Prop}
    (hc : EliminationSpace x c) (h : Run x c fun k d => k ≤ 6+28*x.t*x.t ∧ Q d) :
    Segment x c (eliminationCost x) (eliminationSpaceLimit x) fun d =>
      EliminationSpace x d ∧ Q d := by
  obtain ⟨k, d, run, hk, hd⟩ := h
  have ha (j : ℕ) (hj : j ≤ k) := space_of_agrees hc (run.agrees j hj)
  have hend := ha k le_rfl
  rw [run.iterate] at hend
  exact ⟨k, d, ⟨run.iterate, run.defined, run.cost_sum.trans (time_le x hk),
    fun j hj => eliminationSpace_le (ha j hj)⟩, hend, hd⟩

/-- The pivot rows and permanent elimination registers used by both array fills. -/
structure Fixed (x : Instance) (rows : Array (Fin x.t)) (c : Config) : Prop where
  state : EliminationState x c
  rowsHeld : HoldsRows x rows c
  tables : TableBases c

theorem Fixed.keep {x : Instance} {rows : Array (Fin x.t)} {c d : Config}
    (h : Fixed x rows c)
    (hreg : ∀ a, (a ≤ 70 ∧ a ≠ 56) ∨ (75 ≤ a ∧ a ≤ 78) → d.mem a = c.mem a)
    (hpiv : ∀ j < rows.size, d.mem (eliminationStart x.n+j) = c.mem (eliminationStart x.n+j)) :
    Fixed x rows d := by
  have hr (a : ℕ) (ha : a ≤ 70) (hm : a ≠ 56) : d.mem a = c.mem a :=
    hreg a (Or.inl ⟨ha, hm⟩)
  have ht (a : ℕ) (ha : 75 ≤ a) (hm : a ≤ 78) : d.mem a = c.mem a :=
    hreg a (Or.inr ⟨ha, hm⟩)
  refine ⟨?_, ?_, ?_⟩
  · simpa (disch := decide) only [EliminationState, FirstSetupState, hr] using h.state
  · obtain ⟨h0, h1, h2, h3⟩ := h.rowsHeld
    exact ⟨by rw [ht rank (by decide) (by decide), h0], h1, h2,
      fun j => (hpiv _ j.isLt).trans (h3 j)⟩
  · simpa (disch := decide) only [TableBases, hr, ht] using h.tables

theorem Fixed.readTable_toNat {x : Instance} {rows : Array (Fin x.t)} {c : Config}
    (h : Fixed x rows c) : c.mem readTable = (c.mem readTable).toNat := by
  obtain ⟨_, _, _, _, _, _, _, hfirst, hsecond, _⟩ := h.state
  rcases h.tables with ⟨h, _⟩ | ⟨h, _⟩
  · rw [h, hfirst, Int.toNat_of_nonneg (by positivity)]
  · rw [h, hsecond, Int.toNat_of_nonneg (by positivity)]

theorem Fixed.ranges {x : Instance} {rows : Array (Fin x.t)} {c : Config}
    (h : Fixed x rows c) {b : ℕ} (hb : c.mem readTable = b) :
    eliminationStart x.n + x.t ≤ b ∧ b + 2*x.t*x.t ≤
      eliminationStart x.n + x.t + 4*x.t*x.t := by
  obtain ⟨_, _, _, _, _, _, _, hfirst, hsecond, _⟩ := h.state
  rcases h.tables with ⟨h, _⟩ | ⟨h, _⟩
  · rw [hb, hfirst] at h
    have e : b = eliminationStart x.n+x.t := by exact_mod_cast h
    simp only [Nat.mul_assoc]
    omega
  · rw [hb, hsecond] at h
    have e : b = eliminationStart x.n+x.t+2*x.t*x.t := by exact_mod_cast h
    simp only [Nat.mul_assoc] at e ⊢
    omega

theorem register_mem (x : Instance) {a : ℕ} (h : 56 ≤ a ∧ a < 104) :
    a ∈ Phase.elimination.cells x.t x.n := Finset.mem_union_left _ (Finset.mem_Ico.mpr h)

theorem array_mem (x : Instance) {a : ℕ}
    (h : eliminationStart x.n ≤ a ∧ a < candidateStart x.t x.n) :
    a ∈ Phase.elimination.cells x.t x.n := Finset.mem_union_right _ (Finset.mem_Ico.mpr h)

theorem basic_bounds (x : Instance) :
    512 ≤ coefficientCap x ∧ x.t ≤ coefficientCap x ∧ x.n ≤ coefficientCap x ∧
      4+x.t*x.t ≤ coefficientCap x ∧ 2*x.t*x.t ≤ coefficientCap x ∧ 2*x.t ≤ coefficientCap x := by
  have h := candidate_le_cap x
  unfold candidateStart eliminationStart at h
  have hbc : 9 ≤ x.bc := by
    change 9 ≤ 4*(x.t+x.n+2)*(x.b+x.t+2)+4
    have hm := Nat.mul_le_mul (show 2 ≤ x.t+x.n+2 by omega) (show 2 ≤ x.b+x.t+2 by omega)
    nlinarith
  have ht := Nat.le_mul_self x.t
  have hn := Nat.le_mul_self x.n
  refine ⟨Nat.pow_le_pow_right (show 0 < (2 : ℕ) by decide) hbc, ?_, ?_, ?_, ?_, ?_⟩ <;> nlinarith

end PlanFill

open PlanFill

/-- The current buffer, with the dimensions of the augmented grid. -/
private structure Augmented (x : Instance) (rows : Array (Fin x.t)) (base : ℕ)
    (c : Config) : Prop extends Fixed x rows c where
  buffer : c.mem readTable = base
  columns : c.mem augmentedColumns = rows.size + x.t
  count : c.mem tableCells = rows.size * (rows.size + x.t)

private def gridRow {t : ℕ} (rows : Array (Fin t)) (k : Fin (rows.size*(rows.size+t))) :
    Fin rows.size :=
  ⟨k.val / (rows.size+t), (indices_lt k.isLt).1⟩

private def gridCol {t : ℕ} (rows : Array (Fin t)) (k : Fin (rows.size*(rows.size+t))) : Fin t :=
  let j := k.val % (rows.size+t)
  if h : j < rows.size then rows[j]
  else ⟨j - rows.size, by have := (indices_lt k.isLt).2; omega⟩

private def gridWord (x : Instance) (rows : Array (Fin x.t))
    (k : Fin (rows.size*(rows.size+x.t))) : Listing.Elimination.Word x.bc :=
  ⟨x.G rows[(gridRow rows k).val] (gridCol rows k),
    gramEntry_le_coefficientCap x rows[(gridRow rows k).val] (gridCol rows k)⟩

private def augmentedGrid (x : Instance) (rows : Array (Fin x.t)) (hr : rows.size ≤ x.t) :
    Listing.Elimination.Grid x.t x.bc :=
  ⟨rows.size, rows.size+x.t, hr, by omega, Vector.ofFn (gridWord x rows)⟩

private theorem augmentedGrid_get (x : Instance) (rows : Array (Fin x.t))
    (hr : rows.size ≤ x.t) (i : Fin (rows.size*(rows.size+x.t))) :
    (augmentedGrid x rows hr).words.get i = gridWord x rows i := by
  change (Vector.ofFn (gridWord x rows))[i.val] = _
  rw [Vector.getElem_ofFn]

private theorem proposal_value (x : Instance) (rows : Array (Fin x.t))
    (ht : rows.size ≤ x.t) (hn : rows.size ≤ x.n) :
    (optionElimination x).grid rows = some (augmentedGrid x rows ht) := by
  have hd : rows.size + x.t ≤ 2*x.t := by omega
  simp only [optionElimination, EliminationOption.proposalGrid, EliminationOption.grid, ht, hn,
    hd, and_self, ite_true, dite_true]
  have he (k : Fin (rows.size*(rows.size+x.t))) :
      (do
        let ri ← rows[k.val / (rows.size+x.t)]?
        let j := k.val % (rows.size+x.t)
        let col ← if j < rows.size then rows[j]?.map Fin.val else some (j-rows.size)
        EliminationOption.inputWord x.bc x.G ri.val col) = some (gridWord x rows k) := by
    have hi := (indices_lt k.isLt).1
    rw [getElem?_pos rows _ (by exact hi)]
    unfold gridWord gridRow gridCol
    dsimp only [bind, Option.bind]
    split
    · rename_i h
      have hs : rows[k.val % (rows.size+x.t)]? = some rows[k.val % (rows.size+x.t)] :=
        getElem?_pos rows _ (by exact h)
      rw [hs]
      simp [EliminationOption.inputWord, EliminationOption.word,
        gramEntry_le_coefficientCap x]
      rfl
    · rename_i h
      have hc : k.val % (rows.size+x.t) - rows.size < x.t := by
        have := (indices_lt k.isLt).2
        omega
      simp [EliminationOption.inputWord, EliminationOption.word, hc,
        gramEntry_le_coefficientCap x]
      rfl
  simp_rw [he, vector_eq]
  rfl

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

namespace PlanFill

/-- Read a flat index as the row and column of its grid. -/
theorem fillIndices (x : Instance) {c : Config} {k width columns column : ℕ}
    {Q : ℕ → Config → Prop} (hk : c.mem tableIndex = k)
    (hw : c.mem columns = width) (hpos : 0 < width)
    (hkV : k ≤ coefficientCap x) (hwV : width ≤ coefficientCap x)
    (hcolumns : columns ≤ 103) (hcolumn : column ≤ 103) (hne : columns ≠ tableRow)
    (hmem : column ∈ Phase.elimination.cells x.t x.n)
    (hdiv : listingProgram[c.pc]? = (Elimination.gridIndices tableRow column (reg columns))[0]?)
    (hmod : listingProgram[c.pc + 1]? = (Elimination.gridIndices tableRow column (reg columns))[1]?)
    (next : Run x { ((c.write tableRow (k / width : ℕ)).write column (k % width : ℕ)) with
      pc := c.pc + 2 } fun time d => Q (time + 2) d) :
    Run x c Q := by
  have hw0 : (width : ℤ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hpos
  have hquo : 0 ≤ (k : ℤ) / width := Int.ediv_nonneg (by positivity) (by positivity)
  have hquoV : (k : ℤ) / width ≤ (coefficientCap x : ℤ) := by
    exact_mod_cast (Nat.div_le_self k width).trans hkV
  have hrem : k % width ≤ k := Nat.mod_le _ _
  have hwidth : width ≠ 0 := Nat.ne_of_gt hpos
  have hV := (basic_bounds x).1
  refine Wp.compute (v := (k / width : ℕ)) (hdiv.trans rfl) ?_ ?_
    (register_mem x (by decide)) ?_
  · simp [ArithOp.apply, Operand.val_memory, hk, hw, hwidth, Int.natCast_ediv]
  · fill_fit [hk, hw, ← Int.natCast_ediv]
  · refine Wp.compute (v := (k % width : ℕ)) (hmod.trans rfl) ?_ ?_ hmem ?_
    · simp [Config.write, ArithOp.apply, Operand.val_memory, hk, hw, hwidth,
        show tableIndex ≠ tableRow by decide, hne, Int.natCast_emod]
    · fill_fit [hk, hw, hne, ← Int.natCast_emod]
    · exact next

/-- Set the fill index to zero and skip an empty array. -/
theorem startFill (x : Instance) {c : Config} {count exit : ℕ} {Q : ℕ → Config → Prop}
    (hc : c.mem tableCells = count) (hCount : count ≤ coefficientCap x)
    (hExit : exit ≤ coefficientCap x)
    (hinit : listingProgram[c.pc]? =
      (Code.Elimination.startLoop tableIndex (reg tableCells) exit)[0]?)
    (hskip : listingProgram[c.pc + 1]? =
      (Code.Elimination.startLoop tableIndex (reg tableCells) exit)[1]?)
    (next : Run x { c.write tableIndex 0 with pc := if count = 0 then exit else c.pc+2 }
      fun time d => Q (time + 2) d) :
    Run x c Q := by
  have hV := (basic_bounds x).1
  refine Wp.assign (hinit.trans rfl) (by fits [tableIndex]) (register_mem x (by decide)) ?_
  refine Wp.jumpIf (hskip.trans rfl) (by fill_fit [hc]) ?_
  have he : (0 : ℤ) = (count : ℤ) ↔ count = 0 := by omega
  simpa [Comparison.holds, Config.write, Operand.val_memory, Operand.val_const,
    show tableCells ≠ tableIndex by decide, hc, he] using next

/-- Store one cell and continue while the new index is below the array length. -/
theorem storeFill (x : Instance) {c : Config} {base baseReg valueReg k count entry : ℕ}
    {v : ℤ} {Q : ℕ → Config → Prop}
    (hb : c.mem baseReg = base) (hk : c.mem tableIndex = k) (hv : c.mem valueReg = v)
    (hc : c.mem tableCells = count) (hlt : k < count)
    (hCount : count ≤ coefficientCap x) (haddr : base+k ≤ coefficientCap x)
    (hEntry : entry ≤ coefficientCap x) (hvV : -(coefficientCap x : ℤ) ≤ v ∧ v ≤ coefficientCap x)
    (hbaseReg : baseReg ≤ 103) (hvalueReg : valueReg ≤ 103)
    (haddrMem : base+k ∈ Phase.elimination.cells x.t x.n)
    (hlarge : 104 ≤ base+k)
    (hstore : listingProgram[c.pc]? =
      (Code.Elimination.fill baseReg valueReg (reg tableCells) entry)[0]?)
    (hadd : listingProgram[c.pc + 1]? =
      (Code.Elimination.fill baseReg valueReg (reg tableCells) entry)[1]?)
    (hjump : listingProgram[c.pc + 2]? =
      (Code.Elimination.fill baseReg valueReg (reg tableCells) entry)[2]?)
    (next : Run x { ((c.write (base+k) v).write tableIndex (k+1 : ℕ)) with
        pc := if k+1 = count then c.pc+3 else entry } fun time d => Q (time+3) d) :
    Run x c Q := by
  have hV := (basic_bounds x).1
  have hi : tableIndex ≠ base+k := by unfold tableIndex; omega
  have hcc : tableCells ≠ base+k := by unfold tableCells; omega
  refine Wp.store (a := base+k) (hstore.trans rfl)
    (by fill_norm [hb, hk, Nat.cast_add]) (by fill_fit [hb, hk, hv]) haddrMem ?_
  refine Wp.compute (v := (k+1 : ℕ)) (hadd.trans rfl) ?_ (by fill_fit [hk, hi])
    (register_mem x (by decide)) ?_
  · simp [ArithOp.apply, Operand.val_memory, Operand.val_const, Config.write, hi, hk]
  refine Wp.jumpIf (hjump.trans rfl) (by fill_fit [hc, hcc]) ?_
  have hj : (k : ℤ) + 1 < count ↔ k+1 ≠ count := by omega
  by_cases he : k+1 = count <;>
    simpa [Comparison.holds, Config.write, Operand.val_memory,
      show tableCells ≠ tableIndex by decide, hv, hc, hcc, hj, he] using next

end PlanFill

local macro "fill_cond" "[" ss:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| cond [$ss,*, Config.write, zero_add, workX, firstTableBase, secondTableBase,
    rank, augmentedColumns, tableCells, tableIndex, tableRow, tableColumn, gramRow,
    gramColumn, workZ, pivotRowsBase, readTable, writeTable, previousPivot, workA,
    tableOffset, denominator, coefficientsBase, positiveCap, negativeCap])

local macro "fill_test" n:num "[" ss:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| (
    first
    | (refine Wp.jumpIf_pos (fetch_elimination (i := $n) rfl) ?_ ?_ ?_
       ; fill_cond [$ss,*]; fill_fit [$ss,*])
    | (refine Wp.jumpIf_neg (fetch_elimination (i := $n) rfl) ?_ ?_ ?_
       ; fill_cond [$ss,*]; fill_fit [$ss,*])
    try fill_norm [$ss,*]))

private theorem rejected_le_cap (x : Instance) :
    Elimination.rejected (FirstSetup.code 0 0).length ≤ coefficientCap x :=
  (show Elimination.rejected eliminationAt ≤ 512 by decide).trans (basic_bounds x).1

private theorem startGaussJordan_le_cap (x : Instance) :
    Elimination.startGaussJordan (FirstSetup.code 0 0).length ≤ coefficientCap x :=
  (show Elimination.startGaussJordan eliminationAt ≤ 512 by decide).trans (basic_bounds x).1

private theorem readAugmentedCell_le_cap (x : Instance) :
    Elimination.readAugmentedCell (FirstSetup.code 0 0).length ≤ coefficientCap x :=
  (show Elimination.readAugmentedCell eliminationAt ≤ 512 by decide).trans (basic_bounds x).1

private theorem augmented_cell_prefix (x : Instance) (rows : Array (Fin x.t)) (base : ℕ)
    (k : Fin (rows.size*(rows.size+x.t))) (c : Config)
    (h : Augmented x rows base c) (hp : c.pc = Elimination.readAugmentedCell eliminationAt)
    (hk : c.mem tableIndex = k.val) :
    Run x c fun time d =>
      time ≤ 6 ∧ Augmented x rows base d ∧
      d.pc = Elimination.readAugmentedEntry eliminationAt ∧
      d.mem tableIndex = k.val ∧
      d.mem gramRow = rows[(gridRow rows k).val].val ∧
      d.mem gramColumn = (gridCol rows k).val ∧
      (∀ a, 104 ≤ a → d.mem a = c.mem a) ∧
      d.current = c.current ∧ d.records = c.records := by
  let r := rows.size
  let w := r+x.t
  let count := r*w
  let i := gridRow rows k
  let j := k.val % w
  let ri := rows[i.val]
  let cj := gridCol rows k
  have hri : ri.val < x.t := ri.isLt
  have hcj : cj.val < x.t := cj.isLt
  have hi : i.val < r := i.isLt
  have hj : j < w := (indices_lt k.isLt).2
  have hkl : k.val < count := k.isLt
  have hw : 0 < w := by
    by_contra! hz
    simp [count, Nat.le_zero.mp hz] at hkl
  have hr := h.rowsHeld.1
  have ht : r ≤ x.t := h.rowsHeld.2.1
  have hcount : count ≤ 2*x.t*x.t := by
    simpa [count, r, w, augmentedGrid] using (augmentedGrid x rows ht).cells
  have hwbound : w ≤ 2*x.t := by omega
  have hcountV : count ≤ coefficientCap x := hcount.trans (basic_bounds x).2.2.2.2.1
  have hkV : k.val+1 ≤ coefficientCap x := by omega
  have ⟨hblo, hbhi⟩ := h.toFixed.ranges h.buffer
  have hcap := candidate_le_cap x
  have hx := basic_bounds x
  have hcolJump : Elimination.readPivotColumn (FirstSetup.code 0 0).length ≤ coefficientCap x :=
    (show Elimination.readPivotColumn eliminationAt ≤ 512 by decide).trans hx.1
  have hcolJumpAt : Elimination.readPivotColumn eliminationAt ≤ coefficientCap x := hcolJump
  have hentryJump :
      Elimination.readAugmentedEntry (FirstSetup.code 0 0).length ≤ coefficientCap x :=
    (show Elimination.readAugmentedEntry eliminationAt ≤ 512 by decide).trans hx.1
  have hentryJumpAt : Elimination.readAugmentedEntry eliminationAt ≤ coefficientCap x := hentryJump
  have hs := h.state
  obtain ⟨_, _, _, _, _, _, hbase, _⟩ := hs
  have hib : c.mem (eliminationStart x.n + i.val) = ri.val := h.rowsHeld.2.2.2 i
  have hai : (eliminationStart x.n : ℤ) + i.val =
      ((eliminationStart x.n+i.val : ℕ) : ℤ) := by push_cast; rfl
  have hindex : (c.mem augmentedColumns) = w := h.columns
  have hpivBound (j : ℕ) (hj : j < r) : eliminationStart x.n+j ≤ coefficientCap x := by
    unfold candidateStart at hcap
    omega
  have hbndPiv := hpivBound i.val hi
  have hi104 : 104 ≤ eliminationStart x.n+i.val := by unfold eliminationStart; omega
  have hbaseBound : eliminationStart x.n ≤ coefficientCap x := by
    unfold candidateStart at hcap
    omega
  have hlargePiv (j : ℕ) : 104 ≤ eliminationStart x.n+j := by unfold eliminationStart; omega
  have hpc94 : listingProgram[c.pc]? = eliminationBlock[94]? := by
    rw [hp]
    exact elimination_placed _ (by rw [eliminationBlock_length]; decide)
  refine fillIndices x (columns := augmentedColumns) (column := tableColumn) hk hindex hw
    (by omega) (hwbound.trans hx.2.2.2.2.2) (by decide) (by decide) (by decide)
    (register_mem x (by decide)) (hpc94.trans rfl) ?_ ?_
  · rw [hp]
    exact fetch_elimination (i := 95) rfl
  · rw [hp]
    change Run x { ((c.write tableRow (i.val : ℤ)).write tableColumn (j : ℤ)) with
      pc := eliminationAt + 96 } _
    refine Wp.load (a := eliminationStart x.n+i.val) (fetch_elimination (i := 96) rfl) ?_ ?_
      (register_mem x (by decide)) ?_
    · fill_norm [hbase, hai]
    · fill_fit [hbase, hib]
    · fill_norm [hib]
      by_cases hleft : j < r
      case' pos =>
        have hj' : j < rows.size := hleft
        have hbndPiv' := hpivBound j hleft
        let a : Fin rows.size := ⟨j,hj'⟩
        have hcol : cj = rows[a.val] := by exact dite_eq_left hj'
        have hab : c.mem (eliminationStart x.n+j) = cj.val := by
          rw [hcol]
          exact h.rowsHeld.2.2.2 a
        have hj104 : 104 ≤ eliminationStart x.n+j := hlargePiv j
        fill_test 97 [hr]
        refine Wp.load (a := eliminationStart x.n+j) (fetch_elimination (i := 100) rfl) ?_ ?_
          (register_mem x (by decide)) ?_
        · fill_norm [hbase, Nat.cast_add]
        · fill_fit [hbase, hab]
      case' neg =>
        have hcol : cj.val = j-r := by
          unfold cj gridCol
          exact congrArg Fin.val (dite_eq_right hleft)
        have hsub : (j : ℤ) - (rows.size : ℤ) = cj.val := by
          rw [hcol, Nat.cast_sub (by omega)]
        fill_test 97 [hr]
        fill_write 98 [hr, hsub]
        refine Wp.jump (fetch_elimination (i := 99) rfl) ?_ ?_
        · omega
      all_goals
        apply Wp.done
        refine ⟨by decide, ⟨h.toFixed.keep ?_ ?_, ?_, ?_, ?_⟩, rfl, ?_, ?_, ?_, ?_, rfl, rfl⟩
        · intro b hb
          fill_norm [Config.write]
        · intro b hb
          have hh := hlargePiv b
          fill_norm [Config.write]
        · fill_norm [h.buffer]
        · fill_norm [h.columns]
        · fill_norm [h.count]
        · fill_norm [hk]
        · fill_norm [hib]
          rfl
        · first
          | (fill_norm [hab]; rfl)
          | (fill_norm [hsub]; rfl)
        · intro b hb
          fill_norm [Config.write]

private theorem augmented_cell (x : Instance) (rows : Array (Fin x.t)) (base : ℕ)
    (k : Fin (rows.size*(rows.size+x.t))) (c : Config)
    (h : Augmented x rows base c) (hp : c.pc = Elimination.readAugmentedCell eliminationAt)
    (hk : c.mem tableIndex = k.val) :
    Run x c fun time d =>
      time ≤ 14 ∧ Augmented x rows base d ∧
      d.pc = (if k.val + 1 = rows.size*(rows.size+x.t) then
        Elimination.startGaussJordan eliminationAt
        else Elimination.readAugmentedCell eliminationAt) ∧
      d.mem tableIndex = k.val + 1 ∧ d.mem (base+k.val) = (gridWord x rows k).val ∧
      (∀ l < k.val, d.mem (base+l) = c.mem (base+l)) ∧
      d.current = c.current ∧ d.records = c.records := by
  let r := rows.size
  let w := r+x.t
  let count := r*w
  let i := gridRow rows k
  let ri := rows[i.val]
  let cj := gridCol rows k
  have hri : ri.val < x.t := ri.isLt
  have hcj : cj.val < x.t := cj.isLt
  have hkl : k.val < count := k.isLt
  have ht : r ≤ x.t := h.rowsHeld.2.1
  have hcount : count ≤ 2*x.t*x.t := by
    simpa [count, r, w, augmentedGrid] using (augmentedGrid x rows ht).cells
  have hcountV : count ≤ coefficientCap x := hcount.trans (basic_bounds x).2.2.2.2.1
  have ⟨hblo, hbhi⟩ := h.toFixed.ranges h.buffer
  have hcap := candidate_le_cap x
  have hx := basic_bounds x
  have hreject := rejected_le_cap x
  have hrejectAt : Elimination.rejected eliminationAt ≤ coefficientCap x := hreject
  have hread := readAugmentedCell_le_cap x
  have hreadAt : Elimination.readAugmentedCell eliminationAt ≤ coefficientCap x := hread
  have hval : -(coefficientCap x : ℤ) ≤ x.G ri cj ∧ x.G ri cj ≤ coefficientCap x :=
    word_range (gridWord x rows k)
  have hga := rowIndex_lt hri hcj
  have hgramAddr : 4+ri.val*x.t+cj.val ≤ coefficientCap x := by omega
  have hmul := Nat.mul_le_mul_right x.t (show ri.val ≤ x.t by omega)
  have haddr : base+k.val < candidateStart x.t x.n := by
    unfold candidateStart
    simp only [Nat.mul_assoc] at hcount hbhi ⊢
    omega
  have hlo : eliminationStart x.n ≤ base+k.val := by omega
  have hbnd : base+k.val ≤ coefficientCap x := by omega
  have hb104 : 104 ≤ base := by unfold eliminationStart at hblo; omega
  have hlargePiv (j : ℕ) : 104 ≤ eliminationStart x.n+j := by unfold eliminationStart; omega
  refine (augmented_cell_prefix x rows base k c h hp hk).bind ?_
  intro steps d ⟨hsteps, hd, hpc, hdk, hdri, hdcj, hkeep, hcur, hrec⟩
  change d.mem gramRow = ri.val at hdri
  change d.mem gramColumn = cj.val at hdcj
  obtain ⟨_, _, _, hdp, hdn, _, _⟩ := hd.state
  have hdcount : d.mem tableCells = (count : ℤ) := hd.count
  have hdpos : d.mem positiveCap = (coefficientCap x : ℤ) := by simpa [coefficientCap] using hdp
  have hdneg : d.mem negativeCap = -(coefficientCap x : ℤ) := by simpa [coefficientCap] using hdn
  have hinput : x.input (4+ri.val*x.t+cj.val) = x.G ri cj := inputArray_gram _ _ _ _ _ _
  have hIRange : -(coefficientCap x : ℤ) ≤ x.input (4+ri.val*x.t+cj.val) ∧
      x.input (4+ri.val*x.t+cj.val) ≤ coefficientCap x := by rwa [hinput]
  have hf : listingProgram[d.pc]? = eliminationBlock[101]? := by
    rw [hpc]; exact elimination_placed _ (by rw [eliminationBlock_length]; decide)
  refine Wp.compute (hf.trans rfl) rfl ?_ (register_mem x (by decide)) ?_
  · fill_fit [inputArray_height, hdri, ← Nat.cast_mul]
  · fill_norm [hpc, inputArray_height, hdri]
    refine Wp.loadInput (a := 4+ri.val*x.t+cj.val) (fetch_elimination (i := 102) rfl) ?_ ?_
      (register_mem x (by decide)) ?_
    · fill_norm [hdcj, Nat.cast_add, Nat.cast_mul]
    · fill_fit [hinput, hdcj, ← Nat.cast_mul, ← Nat.cast_add]
    · fill_norm [hinput]
      fill_test 103 [hinput, hdpos]
      fill_test 104 [hinput, hdneg]
      refine storeFill x (baseReg := readTable) (valueReg := workZ)
        (entry := Elimination.readAugmentedCell eliminationAt)
        (by fill_norm [hd.buffer]) (by fill_norm [hdk]) rfl (by fill_norm [hdcount])
        hkl hcountV hbnd hreadAt hval (by decide) (by decide)
        (array_mem x ⟨hlo,haddr⟩) (by omega) (fetch_elimination (i := 105) rfl)
        (fetch_elimination (i := 106) rfl) (fetch_elimination (i := 107) rfl) ?_
      have hb104 : 104 ≤ base+k.val := by omega
      apply Wp.done
      refine ⟨by omega, ⟨hd.toFixed.keep ?_ ?_, ?_, ?_, ?_⟩, rfl, ?_, ?_, ?_, hcur, hrec⟩
      · intro a ha
        fill_norm [Config.write]
      · intro l hl
        have hb := hlargePiv l
        have hdifferent : eliminationStart x.n+l < base+k.val := by omega
        fill_norm [Config.write]
      · fill_norm [hd.buffer]
      · fill_norm [hd.columns]
      · fill_norm [hdcount, count, r, w, Nat.cast_mul, Nat.cast_add]
      · fill_norm [Nat.cast_add, Nat.cast_one]
      · fill_norm [hinput, gridWord, ri, i, cj]
      · intro l hl
        have hlarge : 104 ≤ base+l := by omega
        fill_norm [Config.write]
        exact hkeep _ hlarge

/-- The augmented grid phase implements the row-major reads of the functional model. -/
theorem proposalGrid_contract (x : Instance) : ProposalGridContract x (optionElimination x) := by
  intro c rows hp hs hm hr ht
  let r := rows.size
  let w := r+x.t
  let count := r*w
  let A := augmentedGrid x rows hr.2.1
  have hcount : count ≤ 2*x.t*x.t := by
    simpa [count, r, w, A, augmentedGrid] using A.cells
  have hw : w ≤ 2*x.t := by dsimp [w, r]; have := hr.2.1; omega
  have hrn : r ≤ x.n := hr.2.2.1
  have hrt : r ≤ x.t := hr.2.1
  have hx := basic_bounds x
  have hreject := rejected_le_cap x
  have hrejectAt : Elimination.rejected eliminationAt ≤ coefficientCap x := hreject
  have hau := startGaussJordan_le_cap x
  have hauAt : Elimination.startGaussJordan eliminationAt ≤ coefficientCap x := hau
  have hread := readAugmentedCell_le_cap x
  have hreadAt : Elimination.readAugmentedCell eliminationAt ≤ coefficientCap x := hread
  have hcntV : count ≤ coefficientCap x := hcount.trans hx.2.2.2.2.1
  have hcnt : (r : ℤ) * (w : ℤ) = (count : ℤ) := (Nat.cast_mul r w).symm
  have hcnt' : (r : ℤ) * ((r : ℤ) + x.t) = (count : ℤ) := by
    rw [← Nat.cast_add]
    exact hcnt
  have hfixed : Fixed x rows c := ⟨hs, hr, ht⟩
  let base := (c.mem Reg.readTable).toNat
  have hbase : c.mem Reg.readTable = base := hfixed.readTable_toNat
  have hrank : c.mem rank = r := hr.1
  have hvalue := proposal_value x rows hr.2.1 hr.2.2.1
  change (optionElimination x).grid rows = some A at hvalue
  rw [hvalue]
  have hprefix : Run x c fun steps d =>
      steps ≤ 6 ∧ Augmented x rows base d ∧
      d.pc = (if count = 0 then Elimination.startGaussJordan eliminationAt else
        Elimination.readAugmentedCell eliminationAt) ∧
      d.mem tableIndex = 0 ∧ d.current = c.current ∧ d.records = c.records := by
    have hf : listingProgram[c.pc]? = eliminationBlock[88]? := by
      rw [hp]; exact elimination_placed _ (by rw [eliminationBlock_length]; decide)
    refine Wp.jumpIf_neg (hf.trans rfl) ?_ ?_ ?_
    · fill_cond [hrank, inputArray_height]
    · fill_fit [hrank, inputArray_height]
    · fill_norm [hp]
      fill_test 89 [hrank, inputArray_width]
      fill_write 90 [hrank, inputArray_height, ← Nat.cast_add]
      refine Wp.compute (v := (count : ℤ)) (fetch_elimination (i := 91) rfl) ?_ ?_
        (register_mem x (by decide)) ?_
      · fill_norm [ArithOp.apply, hrank, inputArray_height]
        exact congrArg some hcnt
      · fill_fit [hrank, ← Nat.cast_add, inputArray_height]
      · fill_norm [Config.write]
        refine startFill x (count := count) (exit := Elimination.startGaussJordan eliminationAt)
          rfl hcntV hauAt (fetch_elimination (i := 92) rfl) (fetch_elimination (i := 93) rfl) ?_
        apply Wp.done
        refine ⟨by decide, ⟨hfixed.keep ?_ ?_, ?_, ?_, ?_⟩, rfl, ?_, rfl, rfl⟩
        · intro a ha
          fill_norm [Config.write]
        · intro j hj
          have : 104 ≤ eliminationStart x.n+j := by unfold eliminationStart; omega
          fill_norm [Config.write]
        · fill_norm [hbase]
        · fill_norm [hrank, inputArray_height, Nat.cast_add, r]
        · fill_norm [count, w, r, Nat.cast_add, Nat.cast_mul]
        · rfl
  suffices hrun : Run x c fun steps d => steps ≤ 6+28*x.t*x.t ∧ Augmented x rows base d ∧
      d.pc = Elimination.startGaussJordan eliminationAt ∧
      (∀ k : Fin count, d.mem (base+k.val) = (gridWord x rows k).val) ∧
      d.current = c.current ∧ d.records = c.records by
    obtain ⟨k, d, hrn, hspace, hd, hpc, hfill, hcur, hrec⟩ := PlanFill.segment hm hrun
    refine ⟨k, d, hrn, hd.state, hspace, hcur, hrec, hpc, hd.rowsHeld, ⟨hd.tables, ?_⟩,
      rfl, rfl, hd.columns, hd.count⟩
    intro i
    rw [hd.buffer, Int.toNat_natCast]
    exact (hfill i).trans (congrArg Subtype.val (augmentedGrid_get x rows hr.2.1 i).symm)
  refine (fill x (rate := 14) (v := fun k => (gridWord x rows k).val)
    (augmented_cell x rows base) hprefix).mono ?_
  intro steps e ⟨hsteps, he, hpc, hfill, hcur, hrec⟩
  change steps ≤ 6 + 14 * count at hsteps
  have hh : 14*count ≤ 28*x.t*x.t := calc
    _ ≤ 14*(2*x.t*x.t) := Nat.mul_le_mul_left _ hcount
    _ = _ := by ring
  exact ⟨by omega, he, hpc, hfill, hcur, hrec⟩

end HadamardCount.Listing.Machine
