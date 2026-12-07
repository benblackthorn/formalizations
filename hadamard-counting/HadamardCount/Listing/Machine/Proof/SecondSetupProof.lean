/-
Copyright (c) 2026 Benedek Blackthorn. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HadamardCount.Listing.Machine.Contracts
public import HadamardCount.Listing.Machine.Proof.FirstSetupProof
import HadamardCount.Listing.Machine.Input
import HadamardCount.Listing.Machine.Tactic

/-!
# Setup for the search

The same diagonal loop and clipping proof apply to the full Gram matrix in the
input array and the principal submatrix in memory.
-/

public section

namespace HadamardCount.Listing.Machine

open Code Instructions SetupProof

namespace SecondSetupProof

variable {x : Instance}

private def gramBase (r : Route x) : ℕ :=
  match r with
  | .full => 4
  | .pivot _ => pivotGramBase

private def dimension (r : Route x) : Operand :=
  match r with
  | .full => inp 0
  | .pivot _ => reg Reg.rank

private def reader (r : Route x) : ℕ → Address → Instruction :=
  match r with
  | .full => .loadInput
  | .pivot _ => .load

private theorem placed (r : Route x) : Placed listingProgram r.setupAt
    (SecondSetup.code r.setupAt r.searchAt (dimension r) (gramBase r) (reader r)) := by
  cases r
  · exact fullSetup_placed
  · exact pivotSetup_placed

private theorem fetch {r : Route x} {i : ℕ} {ins : Instruction}
    (h : (SecondSetup.code r.setupAt r.searchAt (dimension r) (gramBase r) (reader r))[i]? =
      some ins) : listingProgram[r.setupAt + i]? = some ins := (placed r).fetch h

private abbrev scanCells : Finset ℕ := Finset.Ico 16 22
private abbrev clipCells : Finset ℕ := Finset.Ico 22 24
private abbrev Scan (r : Route x) := Wp listingProgram x.input (r.valueCap) scanCells
private abbrev Clip (r : Route x) := Wp listingProgram x.input (r.valueCap) clipCells

private theorem label_bounds (r : Route x) :
    r.setupAt + 21 ≤ r.valueCap ∧ r.searchAt ≤ r.valueCap := by
  have hv : 1024 ≤ r.valueCap := labels_le_valueBound r.rows x.n (gramBits r.gram)
  have hb : r.setupAt + 21 ≤ 1024 ∧ r.searchAt ≤ 1024 := by
    cases r
    · change fullSetupAt + 21 ≤ 1024 ∧ fullSearchAt ≤ 1024
      simp only [fullSetupAt_eq, fullSearchAt_eq]
      decide
    · change pivotSetupAt + 21 ≤ 1024 ∧ pivotSearchAt ≤ 1024
      simp only [pivotSetupAt_eq, pivotSearchAt_eq]
      decide
  exact ⟨hb.1.trans hv, hb.2.trans hv⟩

private theorem gramBase_le (r : Route x) : gramBase r ≤ 128 := by
  cases r
  · change 4 ≤ 128
    decide
  · change 128 ≤ 128
    decide

/-- The diagonal entries of the active Gram matrix are at their calculated addresses.
The full route uses the input array, and the pivot route uses the copy in memory. -/
private def Diagonal (r : Route x) (c : Config) : Prop :=
  ∀ i : Fin r.rows,
    (match r with
      | .full => x.input (gramBase r + i.val * (r.rows + 1))
      | .pivot _ => c.mem (gramBase r + i.val * (r.rows + 1))) = r.gram i i

private theorem Diagonal.of_ready {r : Route x} {c : Config} (h : r.ready c) :
    Diagonal r c := by
  cases r with
  | full =>
    intro i
    change x.input (4 + i.val * (x.t + 1)) = x.G i i
    rw [Nat.mul_add, Nat.mul_one, ← Nat.add_assoc]
    exact inputArray_gram _ _ _ _ i i
  | pivot P =>
    intro i
    change c.mem (128 + i.val * (P.r + 1)) = x.G (P.row i) (P.row i)
    rw [Nat.mul_add, Nat.mul_one, ← Nat.add_assoc, Nat.mul_comm i.val P.r]
    exact h.2.2.2.2 i i

private theorem Diagonal.kept {r : Route x} {c c' : Config} (h : Diagonal r c)
    (hm : ∀ a ≥ 128, c'.mem a = c.mem a) : Diagonal r c' := by
  cases r with
  | full => exact h
  | pivot P =>
    intro i
    change c'.mem (128 + i.val * (P.r + 1)) = _
    rw [hm _ (by omega)]
    exact h i

private theorem scan_keeps {r : Route x} {c : Config} {Q : ℕ → Config → Prop}
    (h : Scan r c Q) :
    Scan r c (fun k c' => Q k c' ∧ ∀ a ≥ 128, c'.mem a = c.mem a) := by
  obtain ⟨k, c', hr, hq⟩ := h
  exact ⟨k, c', hr, hq, fun a ha => hr.mem_eq_of_notMem (by simp [scanCells]; omega)⟩

private theorem dimension_val {r : Route x} {c : Config} (h : r.ready c) :
    (dimension r).val x.input c.mem = r.rows := by
  cases r with
  | full => exact inputArray_height _ _ _ _
  | pivot P => exact h.2.2.2.1.1

local syntax "second_fits" (" [" Lean.Parser.Tactic.simpLemma,* "]")? : tactic
local syntax "second_cond" (" [" Lean.Parser.Tactic.simpLemma,* "]")? : tactic
local syntax "second_step " ident num (" [" Lean.Parser.Tactic.simpLemma,* "]")? : tactic

local macro_rules
  | `(tactic| second_fits [$ts,*]) => `(tactic| fits [Reg.searchMaxDiagonal, Reg.searchRows,
      Reg.searchStride, Reg.diagonalIndex, Reg.searchDiagonalAddress, Reg.diagonalEntry,
      Reg.searchBound, Reg.negSearchBound, Reg.entryLimit, SecondSetup.scanDiagonal,
      SecondSetup.nextDiagonal, SecondSetup.clipBound, SecondSetup.useBound,
      SecondSetup.clipAlphabet, SecondSetup.negateBound, scanCells, clipCells, $ts,*])
  | `(tactic| second_fits) => `(tactic| second_fits [])

local macro_rules
  | `(tactic| second_cond [$ts,*]) => `(tactic| cond [Reg.searchMaxDiagonal, Reg.searchRows,
      Reg.searchStride, Reg.diagonalIndex, Reg.searchDiagonalAddress, Reg.diagonalEntry,
      Reg.searchBound, Reg.negSearchBound, Reg.entryLimit, $ts,*])
  | `(tactic| second_cond) => `(tactic| second_cond [])

local macro_rules
  | `(tactic| second_step $r $i [$ts,*]) =>
    `(tactic| ram_step (fetch := fetch (r := $r) (i := $i) rfl)
      [Reg.searchMaxDiagonal, Reg.searchRows, Reg.searchStride, Reg.diagonalIndex,
       Reg.searchDiagonalAddress, Reg.diagonalEntry, Reg.searchBound, Reg.negSearchBound,
       Reg.entryLimit, SecondSetup.scanDiagonal, SecondSetup.nextDiagonal, SecondSetup.clipBound,
       SecondSetup.useBound, SecondSetup.clipAlphabet, SecondSetup.negateBound,
       scanCells, clipCells, $ts,*])
  | `(tactic| second_step $r $i) => `(tactic| second_step $r $i [])

private theorem read_diagonal (r : Route x) (c : Config) (i : Fin r.rows)
    (hp : c.pc = r.setupAt + 6) (ha : c.mem 20 = (gramBase r + i.val * (r.rows + 1) : ℕ))
    (hd : Diagonal r c) {Q : ℕ → Config → Prop}
    (h : Scan r {c.write 21 (r.gram i i) with pc := r.setupAt + 7} fun k c' => Q (k + 1) c') :
    Scan r c Q := by
  have hlabel : 1024 ≤ r.valueCap := labels_le_valueBound r.rows x.n (gramBits r.gram)
  have hcursor : 128 + r.rows * (r.rows + 1) ≤ r.valueCap :=
    cursor_le_valueBound r.rows x.n (gramBits r.gram)
  have hm := Nat.mul_le_mul_right (r.rows + 1) i.isLt.le
  have hbase := gramBase_le r
  have haV : gramBase r + i.val * (r.rows + 1) ≤ r.valueCap := by omega
  have hz : -(r.valueCap : ℤ) ≤ r.gram i i ∧ r.gram i i ≤ r.valueCap := by
    have : (r.gram i i).natAbs ≤ r.valueCap :=
      (entry_le r.gram i i).trans (magnitude_le_valueBound r.gram x.n)
    omega
  have had : Address.val c.mem (offset 0 20) = (gramBase r + i.val * (r.rows + 1) : ℕ) := by
    simp [ha]
  have hread := hd i
  cases r with
  | full =>
    change x.input (gramBase (.full (x := x)) + i.val * (Route.full.rows + 1)) = _ at hread
    refine Wp.loadInput (a := gramBase (.full (x := x)) + i.val * (Route.full.rows + 1))
      (hp ▸ fetch (r := .full) (i := 6) rfl) had ?_ (by decide) ?_
    · second_fits [ha, hread]
    · simpa only [hp, hread] using h
  | pivot P =>
    change c.mem (gramBase (.pivot (x := x) P) + i.val * ((Route.pivot P).rows + 1)) = _ at hread
    refine Wp.load (a := gramBase (.pivot (x := x) P) + i.val * ((Route.pivot P).rows + 1))
      (hp ▸ fetch (r := .pivot P) (i := 6) rfl) had ?_ (by decide) ?_
    · second_fits [ha, hread]
    · simpa only [hp, hread] using h

private theorem scan_entry (r : Route x) (i : ℕ) (hi : i < r.rows)
    (c : Config) (hp : c.pc = r.setupAt + 6) (hi₀ : c.mem 19 = i)
    (ha : c.mem 20 = (gramBase r + i * (r.rows + 1) : ℕ))
    (hm : c.mem 17 = r.rows) (hs : c.mem 18 = (r.rows + 1 : ℕ))
    (hd : c.mem 16 = diagonalMax r.gram i) (hread : Diagonal r c) :
    Scan r c fun k c' =>
      k ≤ 6 ∧ c'.pc = (if i + 1 < r.rows then r.setupAt + 6 else r.setupAt + 12) ∧
        c'.mem 19 = (i + 1 : ℕ) ∧ c'.mem 20 = (gramBase r + (i + 1) * (r.rows + 1) : ℕ) ∧
        c'.mem 17 = r.rows ∧ c'.mem 18 = (r.rows + 1 : ℕ) ∧
        c'.mem 16 = diagonalMax r.gram (i + 1) ∧
        c'.current = c.current ∧ c'.records = c.records := by
  obtain ⟨pc, mem, wr, recs, cur⟩ := c
  simp only at hp hi₀ ha hm hs hd
  subst pc
  have hlabel : 1024 ≤ r.valueCap := labels_le_valueBound r.rows x.n (gramBits r.gram)
  obtain ⟨hpc, _⟩ := label_bounds r
  have hcursor : 128 + r.rows * (r.rows + 1) ≤ r.valueCap :=
    cursor_le_valueBound r.rows x.n (gramBits r.gram)
  have hbase := gramBase_le r
  have hmul : (i + 1) * (r.rows + 1) ≤ r.rows * (r.rows + 1) :=
    Nat.mul_le_mul_right _ (by omega)
  have hmul' := Nat.mul_le_mul_right (r.rows + 1) hi.le
  have hhead : r.rows + 1 ≤ r.valueCap := by rw [Nat.mul_add, Nat.mul_one] at hcursor; omega
  have haddr₂ : gramBase r + (i + 1) * (r.rows + 1) ≤ r.valueCap := by omega
  have he : gramBase r + i * (r.rows + 1) + (r.rows + 1) =
      gramBase r + (i + 1) * (r.rows + 1) := by ring
  have haddr₂' : (↑(gramBase r + i * (r.rows + 1)) : ℤ) + ↑(r.rows + 1) ≤ r.valueCap := by
    rw [← Nat.cast_add, he]
    exact_mod_cast haddr₂
  let j : Fin r.rows := ⟨i,hi⟩
  let z := r.gram j j
  have hval : -(r.valueCap : ℤ) ≤ z ∧ z ≤ r.valueCap := by
    have : z.natAbs ≤ r.valueCap := (entry_le r.gram j j).trans (magnitude_le_valueBound r.gram x.n)
    omega
  have hmax : diagonalMax r.gram i ≤ r.valueCap := (diagonalMax_le r.gram i).trans
    (magnitude_le_valueBound r.gram x.n)
  have hn : (diagonalMax r.gram (i + 1) : ℤ) = max (diagonalMax r.gram i : ℤ) z :=
    (cast_max_diagonal _ _).trans
      (congrArg (max (diagonalMax r.gram i : ℤ)) (Setup.cell_val r.gram j j))
  refine read_diagonal r _ j rfl ha hread ?_
  norm
  by_cases hle : z ≤ (diagonalMax r.gram i : ℤ)
  · refine Wp.jumpIf_pos (fetch (r := r) (i := 7) rfl)
      (by second_cond [hd]) (by second_fits [hd]) ?_
    refine Wp.compute (fetch (r := r) (i := 9) rfl) rfl ?_ (by decide) ?_
    · second_fits [ha, hs]
    norm [ha, hs, Reg.searchDiagonalAddress, Reg.searchStride, Reg.searchMaxDiagonal,
      Reg.diagonalEntry]
    second_step r 10 [hi₀]
    by_cases hlt : i + 1 < r.rows
    · second_step r 11 [hm]
      apply Wp.done
      simp [hlt, hm, hs, hd, hn, max_eq_left hle]; ring
    · second_step r 11 [hm]
      apply Wp.done
      simp [hlt, hm, hs, hd, hn, max_eq_left hle]; ring
  · refine Wp.jumpIf_neg (fetch (r := r) (i := 7) rfl)
      (by second_cond [hd]) (by second_fits [hd]) ?_
    second_step r 8
    refine Wp.compute (fetch (r := r) (i := 9) rfl) rfl ?_ (by decide) ?_
    · second_fits [ha, hs]
    norm [ha, hs, Reg.searchDiagonalAddress, Reg.searchStride, Reg.searchMaxDiagonal,
      Reg.diagonalEntry]
    second_step r 10 [hi₀]
    by_cases hlt : i + 1 < r.rows
    · second_step r 11 [hm]
      apply Wp.done
      simp [hlt, hm, hs, hn, max_eq_right (le_of_not_ge hle), z]; ring
    · second_step r 11 [hm]
      apply Wp.done
      simp [hlt, hm, hs, hn, max_eq_right (le_of_not_ge hle), z]; ring

private theorem scan_diagonal (r : Route x) (remaining : ℕ) :
    ∀ (i : ℕ), i + remaining + 1 = r.rows →
    ∀ (c : Config), c.pc = r.setupAt + 6 → c.mem 19 = i →
      c.mem 20 = (gramBase r + i * (r.rows + 1) : ℕ) → c.mem 17 = r.rows →
      c.mem 18 = (r.rows + 1 : ℕ) → c.mem 16 = diagonalMax r.gram i → Diagonal r c →
    Scan r c fun k c' =>
      k ≤ 6 * (remaining + 1) ∧ c'.pc = r.setupAt + 12 ∧ c'.mem 17 = r.rows ∧
        c'.mem 18 = (r.rows + 1 : ℕ) ∧ c'.mem 16 = maxDiag r.gram ∧
        c'.current = c.current ∧ c'.records = c.records := by
  induction remaining with
  | zero =>
    intro i hi c hp hi₀ ha hm hs hd hf
    refine (scan_entry r i (by omega) c hp hi₀ ha hm hs hd hf).mono ?_
    rintro k c' ⟨hk, hp', _, _, hm', hs', hd', hcur, hrec⟩
    have he : i + 1 = r.rows := by omega
    simp only [he, lt_self_iff_false, ↓reduceIte] at hp'
    exact ⟨by omega, hp', hm', hs', hd'.trans (congrArg Int.ofNat
      ((congrArg (diagonalMax r.gram) he).trans (diagonalMax_eq r.gram))), hcur, hrec⟩
  | succ k ih =>
    intro i hi c hp hi₀ ha hm hs hd hf
    refine (scan_keeps (scan_entry r i (by omega) c hp hi₀ ha hm hs hd hf)).bind ?_
    rintro k₁ c₁ ⟨⟨hk₁, hp', hi', ha', hm', hs', hd', hcur, hrec⟩, hkeep⟩
    have hlt : i + 1 < r.rows := by omega
    simp only [hlt, ↓reduceIte] at hp'
    refine (ih (i + 1) (by omega) c₁ hp' hi' ha' hm' hs' hd' (hf.kept hkeep)).mono ?_
    rintro k₂ c₂ ⟨hk₂, hp₂, hm₂, hs₂, hd₂, hcur₂, hrec₂⟩
    exact ⟨by omega, hp₂, hm₂, hs₂, hd₂, hcur₂.trans hcur, hrec₂.trans hrec⟩

private theorem scan_setup (r : Route x) (c : Config) (hp : c.pc = r.setupAt)
    (h : r.ready c) :
    Scan r c fun k c' =>
      k ≤ 6 + 6 * r.rows ∧ c'.pc = r.setupAt + 12 ∧
        c'.mem 17 = r.rows ∧ c'.mem 18 = (r.rows + 1 : ℕ) ∧
        c'.mem 16 = maxDiag r.gram ∧ c'.current = c.current ∧ c'.records = c.records := by
  obtain ⟨pc, mem, wr, recs, cur⟩ := c
  simp only at hp
  subst pc
  have hdim : (dimension r).val x.input mem = r.rows := dimension_val h
  have hread := Diagonal.of_ready h
  have hlabel : 1024 ≤ r.valueCap := labels_le_valueBound r.rows x.n (gramBits r.gram)
  obtain ⟨hpc, _⟩ := label_bounds r
  have hbase := gramBase_le r
  have hcursor : 128 + r.rows * (r.rows + 1) ≤ r.valueCap :=
    cursor_le_valueBound r.rows x.n (gramBits r.gram)
  have hhead : r.rows + 1 ≤ r.valueCap := by rw [Nat.mul_add, Nat.mul_one] at hcursor; omega
  have hfit :
      InRange (r.valueCap) (17 :: (dimension r).ints x.input (Function.update mem 16 0)) := by
    cases r with
    | full =>
      have hin : x.input 0 = x.t := inputArray_height _ _ _ _
      change InRange (valueBound x.t x.n (gramBits x.G)) _
      have hh : x.t + 1 ≤ valueBound x.t x.n (gramBits x.G) := hhead
      have hbaseWord : 1024 ≤ valueBound x.t x.n (gramBits x.G) := hlabel
      second_fits [dimension, hin, Route.rows]
    | pivot P =>
      have hm : mem Reg.rank = P.r := h.2.2.2.1.1
      let v := valueBound P.r x.n (gramBits (x.G.submatrix P.row P.row))
      change InRange v _
      have hh : P.r + 1 ≤ v := hhead
      have hbaseWord : 1024 ≤ v := hlabel
      second_fits [dimension, Reg.rank, hm, Route.rows]
  second_step r 0
  refine Wp.assign (fetch (r := r) (i := 1) rfl) hfit (by decide) ?_
  have hdim' : (dimension r).val x.input (Function.update mem 16 0) = r.rows := by
    cases r with
    | full => exact hdim
    | pivot P => simpa [dimension, Reg.rank] using hdim
  norm [hdim']
  second_step r 2
  by_cases hm : r.rows = 0
  · second_step r 3
    have hd : maxDiag r.gram = 0 := (diagonalMax_eq r.gram).symm.trans
      (congrArg (diagonalMax r.gram) hm)
    apply Wp.done
    simp [hm, hd]
  · second_step r 3
    second_step r 4
    second_step r 5
    refine (scan_diagonal r (r.rows - 1) 0 (by omega) _ rfl (by simp) (by simp)
      (by simp) (by simp [Nat.cast_add]) (by simp [prefixMax]) ?_).mono ?_
    · apply Diagonal.kept hread
      intro a ha
      simp only [Function.update_of_ne (show a ≠ 20 by omega),
        Function.update_of_ne (show a ≠ 19 by omega), Function.update_of_ne (show a ≠ 18 by omega),
        Function.update_of_ne (show a ≠ 17 by omega), Function.update_of_ne (show a ≠ 16 by omega)]
    · rintro k c' ⟨hk, hp', hm', hs', hd, hcur, hrec⟩
      exact ⟨by omega, hp', hm', hs', hd, hcur, hrec⟩

private theorem clip_setup (r : Route x) (c : Config) (hb : c.mem 9 = x.E)
    (hd : c.mem 16 = maxDiag r.gram)
    (hp : c.pc = if c.mem 9 < c.mem 16 then r.setupAt + 15 else r.setupAt + 13) :
    Clip r c fun k c' =>
      k ≤ 7 ∧ c'.pc = r.searchAt ∧ c'.mem 22 = r.E ∧ c'.mem 23 = -(r.E : ℤ) ∧
        c'.current = c.current ∧ c'.records = c.records := by
  obtain ⟨pc, mem, wr, recs, cur⟩ := c
  simp only at hb hd hp
  have hlabel : 1024 ≤ r.valueCap := labels_le_valueBound r.rows x.n (gramBits r.gram)
  obtain ⟨hpc, hsearch⟩ := label_bounds r
  have hmax : maxDiag r.gram ≤ r.valueCap := (maxDiag_le_maxEntry r.gram).trans
    (magnitude_le_valueBound r.gram x.n)
  let L := min (maxDiag r.gram) x.E
  have hL : L ≤ r.valueCap := (min_le_left _ _).trans hmax
  have hE : r.E ≤ r.valueCap := (radius_le_maxEntry _ _ r.gram).trans
    (magnitude_le_valueBound r.gram x.n)
  have hinput : x.input 2 = x.D.position := inputArray_alphabet _ _ _ _
  have last (d : Config) (hpc : d.pc = r.setupAt + 19) (he : d.mem 22 = r.E)
      (hcur : d.current = cur) (hrec : d.records = recs) :
      Clip r d fun k c' =>
        k ≤ 2 ∧ c'.pc = r.searchAt ∧ c'.mem 22 = r.E ∧ c'.mem 23 = -(r.E : ℤ) ∧
          c'.current = cur ∧ c'.records = recs := by
    obtain ⟨pc, dm, dw, dr, dc⟩ := d
    simp only at hpc he hcur hrec
    subst pc dr dc
    second_step r 19 [he]
    second_step r 20
    exact Wp.done ⟨by decide, rfl, by simp [he], by simp, rfl, rfl⟩
  have alphabet (d : Config) (hp : d.pc = r.setupAt + 16) (he : d.mem 22 = L)
      (hcur : d.current = cur) (hrec : d.records = recs) :
      Clip r d fun k c' =>
        k ≤ 5 ∧ c'.pc = r.searchAt ∧ c'.mem 22 = r.E ∧ c'.mem 23 = -(r.E : ℤ) ∧
          c'.current = cur ∧ c'.records = recs := by
    obtain ⟨pc, dm, dw, dr, dc⟩ := d
    simp only at hp he hcur hrec
    subst pc dr dc
    cases hD : x.D with
    | integers =>
      second_step r 16 [hinput, hD, Alphabet.position]
      refine (last _ rfl (by simpa [Route.E, clippedBound, clip, hD, L] using he) rfl rfl).mono ?_
      intro k c' hk
      exact ⟨by omega, hk.2⟩
    | sign | ternary =>
      second_step r 16 [hinput, hD, Alphabet.position]
      by_cases hL₁ : L ≤ 1
      · second_step r 17 [he]
        refine (last _ rfl ?_ rfl rfl).mono ?_
        · simpa [Route.E, clippedBound, clip, hD, ← show L = min (maxDiag r.gram) x.E by rfl,
            min_eq_right hL₁] using he
        · intro k c' hk
          exact ⟨by omega, hk.2⟩
      · second_step r 17 [he]
        second_step r 18
        refine (last _ rfl ?_ rfl rfl).mono ?_
        · simp [Route.E, clippedBound, clip, hD, ← show L = min (maxDiag r.gram) x.E by rfl,
            min_eq_left (le_of_not_ge hL₁)]
        · intro k c' hk
          exact ⟨by omega, hk.2⟩
  by_cases hlt : x.E < maxDiag r.gram
  · have hlt' : mem 9 < mem 16 := by rw [hb, hd]; exact_mod_cast hlt
    have hp' : pc = r.setupAt + 15 := by simpa [hlt'] using hp
    subst pc
    have hb' : x.E ≤ r.valueCap := hlt.le.trans hmax
    second_step r 15 [hb]
    refine (alphabet _ rfl ?_ rfl rfl).mono ?_
    · simp [L, min_eq_right hlt.le]
    · intro k c' hk
      exact ⟨by omega, hk.2⟩
  · have hlt' : ¬ mem 9 < mem 16 := by rw [hb, hd]; exact_mod_cast hlt
    have hp' : pc = r.setupAt + 13 := by simpa [hlt'] using hp
    subst pc
    second_step r 13 [hd]
    second_step r 14
    refine (alphabet _ rfl ?_ rfl rfl).mono ?_
    · simp [L, min_eq_left (le_of_not_gt hlt)]
    · intro k c' hk
      exact ⟨by omega, hk.2⟩

private theorem ready_kept (r : Route x) {c c' : Config} (h : r.ready c)
    (hm : ∀ a, a < 16 ∨ 24 ≤ a → c'.mem a = c.mem a) : r.ready c' := by
  obtain ⟨hn, he, hr⟩ := h
  have first : FirstSetupState x c' := by
    simpa only [FirstSetupState, hm _ (Or.inl (by decide : Reg.maximumEntry < 16)),
      hm _ (Or.inl (by decide : Reg.maxDiagonal < 16)),
      hm _ (Or.inl (by decide : Reg.nonnegative < 16)),
      hm _ (Or.inl (by decide : Reg.entryLimit < 16))] using he.1
  have fixed (a : ℕ) (ha : 24 ≤ a) := hm a (Or.inr ha)
  have elim : EliminationState x c' := by
    refine ⟨first, ?_⟩
    simpa only [fixed Reg.gramBitCount (by decide), fixed Reg.coefficientBits (by decide),
      fixed Reg.positiveCap (by decide), fixed Reg.negativeCap (by decide),
      fixed Reg.gramCells (by decide), fixed Reg.pivotRowsBase (by decide),
      fixed Reg.firstTableBase (by decide), fixed Reg.secondTableBase (by decide),
      fixed Reg.termsBase (by decide), fixed Reg.coefficientsBase (by decide),
      fixed Reg.candidateBase (by decide), fixed Reg.fullStackBase (by decide)] using he.2
  refine ⟨hn, elim, ?_⟩
  cases r with
  | full => exact hr
  | pivot P =>
    obtain ⟨hplan, hholds, hgram⟩ := hr
    have hrows : c.mem Reg.pivotRowsBase = eliminationStart x.n := he.2.2.2.2.2.2.1
    have hcoeff : c.mem Reg.coefficientsBase = eliminationStart x.n + 2 * x.t + 4 * x.t * x.t :=
      he.2.2.2.2.2.2.2.2.2.2.1
    have hp (a : Fin P.r) : 24 ≤ (c.mem Reg.pivotRowsBase).toNat + a := by
      rw [hrows, Int.toNat_natCast]
      unfold eliminationStart
      omega
    have hq (i : Fin x.t) (a : Fin P.r) :
        24 ≤ (c.mem Reg.coefficientsBase).toNat + P.r * i + a := by
      have hcoeff' : c.mem Reg.coefficientsBase =
          (↑(eliminationStart x.n + 2 * x.t + 4 * x.t * x.t) : ℤ) := by
        push_cast
        exact hcoeff
      rw [hcoeff', Int.toNat_natCast]
      unfold eliminationStart
      omega
    refine ⟨hplan, ?_, ?_⟩
    · obtain ⟨hrank, hden, hpr, hco, hrow, hcoef⟩ := hholds
      change c.mem Reg.rank = _ at hrank
      change c.mem Reg.denominator = _ at hden
      refine ⟨(fixed Reg.rank (by decide)).trans hrank,
        (fixed Reg.denominator (by decide)).trans hden, ?_, ?_, ?_, ?_⟩
      · simpa only [planCells, fixed Reg.pivotRowsBase (by decide)] using hpr
      · simpa only [planCells, fixed Reg.coefficientsBase (by decide)] using hco
      · intro a
        simpa only [planCells, fixed Reg.pivotRowsBase (by decide), fixed _ (hp a)] using hrow a
      · intro i a
        simpa only [planCells, fixed Reg.coefficientsBase (by decide), fixed _ (hq i a)]
          using hcoef i a
    · intro i j
      change c'.mem (128 + P.r * i.val + j.val) = _
      rw [fixed _ (by omega)]
      exact hgram i j

/-- The two routes use the same setup, with the diagonal taken from the active Gram matrix. -/
theorem _root_.HadamardCount.Listing.Machine.secondSetup_contract : SecondSetupContract := by
  intro x r c hp hready hspace
  obtain ⟨k, d, pre, hk, hp', hm, hs, hd, hcur, hrec⟩ := scan_setup r c hp hready
  have hV : bits (r.valueCap : ℕ) ≤ r.W := valueBound_bits r.rows x.n (gramBits r.gram)
  have hlabel : 1024 ≤ r.valueCap := labels_le_valueBound r.rows x.n (gramBits r.gram)
  obtain ⟨hpc, _⟩ := label_bounds r
  have hmax : maxDiag r.gram ≤ r.valueCap := (maxDiag_le_maxEntry r.gram).trans
    (magnitude_le_valueBound r.gram x.n)
  let unit := (bits (r.valueCap : ℕ) + 1) ^ 2
  have hunit : unit ≤ (r.W + 1) ^ 2 := Nat.pow_le_pow_left (Nat.succ_le_succ hV) _
  have hbudget : space x.input x.size c + (6 + 2) * (bits (r.valueCap : ℕ) + 1) ≤ r.baseSpace := by
    change _ ≤ r.beforeSetupSpace + r.setup.space
    rw [prepare_space]
    change _ ≤ r.beforeSetupSpace +
      ((20 + r.rows * r.rows + 2 * r.rows + x.n) * (r.W + 1) + boundBits (some x.E))
    have hmul := Nat.mul_le_mul_right (r.W + 1)
      (show 8 ≤ 20 + r.rows * r.rows + 2 * r.rows + x.n by omega)
    omega
  have hpre_card : scanCells.card = 6 := by decide
  have hpost_card : clipCells.card = 2 := by decide
  have hpre :
      space x.input x.size c + scanCells.card * (bits (r.valueCap : ℕ) + 1) ≤ r.baseSpace := by
    rw [hpre_card]
    omega
  have hmem_pre : ∀ a, a < 16 ∨ 22 ≤ a → d.mem a = c.mem a :=
    fun a ha => pre.mem_eq_of_notMem (by simp [scanCells]; omega)
  have hb : d.mem 9 = x.E := (hmem_pre 9 (by omega)).trans hready.2.1.1.2.2.2
  have hds := (pre.agrees k le_rfl).space_le (I := x.input) x.size
  rw [pre.iterate] at hds
  let e := {d with pc := if d.mem 9 < d.mem 16 then r.setupAt + 15 else r.setupAt + 13 }
  have hf : listingProgram[d.pc]? =
      some (.jumpIf .lt (reg 9) (reg 16) (r.setupAt + 15)) :=
    hp' ▸ fetch (r := r) (i := 12) rfl
  have hstep : step listingProgram x.input d = some e := by
    unfold step
    rw [hf]
    by_cases h : d.mem 9 < d.mem 16 <;>
      simp only [Instruction.exec, Comparison.holds, Operand.val_memory, e, hp',
        reg, h, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte]
  have hwide : cost listingProgram x.input d ≤ unit + (bits (x.E : ℕ) + 1) ^ 2 := by
    apply cost_le_wide hf
    change InRange (max (r.valueCap) x.E) [9, d.mem 9, 16, d.mem 16, (r.setupAt + 15 : ℕ)]
    have hv := le_max_left (r.valueCap) x.E
    have hb' := le_max_right (r.valueCap) x.E
    simp only [inRange_cons, inRange_nil, hb, hd, and_true]
    omega
  have hws : space x.input x.size d ≤ r.baseSpace := hds.trans hpre
  have hw : Within listingProgram x.input x.size d 1
      (unit + (bits (x.E : ℕ) + 1) ^ 2) r.baseSpace e :=
    Within.single hstep hwide hws hws
  obtain ⟨j, f, post, hj, hp'', he, hne, hcur', hrec'⟩ := clip_setup r e hb hd rfl
  have hclip :
      space x.input x.size e + clipCells.card * (bits (r.valueCap : ℕ) + 1) ≤ r.baseSpace := by
    change space x.input x.size d + clipCells.card * (bits (r.valueCap : ℕ) + 1) ≤ r.baseSpace
    rw [hpre_card] at hds
    rw [hpost_card]
    omega
  have hmem_post : ∀ a, a < 22 ∨ 24 ≤ a → f.mem a = e.mem a :=
    fun a ha => post.mem_eq_of_notMem (by simp [clipCells]; omega)
  have hmem : ∀ a, a < 16 ∨ 24 ≤ a → f.mem a = c.mem a := fun a ha =>
    (hmem_post a (by omega)).trans (hmem_pre a (by omega))
  have hcost : k * unit + (unit + (bits (x.E : ℕ) + 1) ^ 2) + j * unit ≤ r.setup.spent := by
    rw [prepare_spent]
    change _ ≤ (10 * r.rows * r.rows + 14 * r.rows + 4 * x.n + 20) * (r.W + 1) ^ 2 +
      4 * (boundBits (some x.E) + 1) ^ 2
    have hk' : k + 1 + j ≤ 10 * r.rows * r.rows + 14 * r.rows + 4 * x.n + 20 := by nlinarith
    have htime := Nat.mul_le_mul hk' hunit
    have hbits : (bits (x.E : ℕ) + 1) ^ 2 ≤ (boundBits (some x.E) + 1) ^ 2 :=
      Nat.pow_le_pow_left (Nat.succ_le_succ (bits_bound x.E)) 2
    have hsum : k * unit + (unit + (bits (x.E : ℕ) + 1) ^ 2) + j * unit =
        (k + 1 + j) * unit + (bits (x.E : ℕ) + 1) ^ 2 := by ring
    rw [hsum]
    exact Nat.add_le_add htime (by omega)
  have run := ((pre.within hpre).trans hw).trans (post.within hclip)
  exact ⟨k + 1 + j, f, ⟨run.reach, run.defined, run.time_le.trans hcost, run.space_le⟩, hp'',
    ⟨ready_kept r hready hmem, (hmem_post 17 (by omega)).trans hm,
      (hmem_post 18 (by omega)).trans hs, (hmem_post 16 (by omega)).trans hd, he, hne⟩,
    hcur'.trans hcur, hrec'.trans hrec⟩

end SecondSetupProof

end HadamardCount.Listing.Machine
