/-
Copyright (c) 2026 Benedek Blackthorn. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HadamardCount.Listing.Machine.Contracts
import HadamardCount.Listing.Machine.Tactic
import HadamardCount.Listing.Machine.Input

/-! # The copy of the pivot Gram matrix -/

public section

namespace HadamardCount.Listing.Machine

open Code Reg Instructions

private abbrev copyCells (r : ℕ) : Finset ℕ :=
  Finset.Ico 24 31 ∪ Finset.Ico pivotGramBase (pivotGramBase + r * r)

private abbrev CopyRun (x : Instance) (P : Plan x.t) (c : Config) :=
  Wp listingProgram x.input (2 ^ x.W - 1) (copyCells P.r) c

private def CopySource (x : Instance) (P : Plan x.t) (c : Config) : Prop :=
  c.mem rank = P.r ∧ c.mem pivotRowsBase = eliminationStart x.n ∧
    ∀ a : Fin P.r, c.mem (eliminationStart x.n + a.val) = (P.row a).val

private def Copied (x : Instance) (P : Plan x.t) (q : ℕ) (c : Config) : Prop :=
  ∀ i j : Fin P.r, i.val * P.r + j.val < q →
    c.mem (pivotGramBase + i.val * P.r + j.val) = x.G (P.row i) (P.row j)

private theorem copy_mem (r a : ℕ) (h₁ : a < 24 ∨ 31 ≤ a)
    (h₂ : a < pivotGramBase ∨ pivotGramBase + r * r ≤ a) : a ∉ copyCells r := by
  simp only [Finset.mem_union, Finset.mem_Ico]
  omega

private theorem keep_mem {r V : ℕ} {c c' : Config} (h : Agrees (copyCells r) V c c')
    {a : ℕ} (ha : a ∉ copyCells r) : c'.mem a = c.mem a :=
  (h a).resolve_right (fun h' => ha h'.1) |>.1

private theorem pivot_source {x : Instance} {P : Plan x.t} {c : Config}
    (he : EliminationState x c) (hp : planCells.Holds P c.mem) : CopySource x P c := by
  have hb := he.2.2.2.2.2.2.1
  refine ⟨hp.1, hb, fun a => ?_⟩
  simpa only [planCells, hb, Int.toNat_natCast] using hp.2.2.2.2.1 a

private theorem pivot_copy_width (x : Instance) :
    1024 + 8 * (x.n * x.n) + 8 * (x.t * x.t) + 8 * x.t + 8 * x.n ≤ 2 ^ x.W - 1 ∧
    maxEntry x.G ≤ 2 ^ x.W - 1 := by
  let H := coreWidth x.t x.n x.b
  have hp {k : ℕ} (hk : k ≤ H) : 2 ^ k ≤ 2 ^ H := Nat.pow_le_pow_right (by decide) hk
  have ht : x.t ≤ 2 ^ H :=
    (Nat.lt_two_pow_self (n := x.t)).le.trans (hp (by dsimp [H, coreWidth]; omega))
  have hn : x.n ≤ 2 ^ H :=
    (Nat.lt_two_pow_self (n := x.n)).le.trans (hp (by dsimp [H, coreWidth]; omega))
  have htt : x.t * x.t ≤ 2 ^ H := by
    refine (Nat.mul_le_mul (Nat.lt_two_pow_self (n := x.t)).le Nat.lt_two_pow_self.le).trans ?_
    rw [← pow_add]
    exact hp (by dsimp [H, coreWidth]; omega)
  have hnn : x.n * x.n ≤ 2 ^ H := by
    refine (Nat.mul_le_mul (Nat.lt_two_pow_self (n := x.n)).le Nat.lt_two_pow_self.le).trans ?_
    rw [← pow_add]
    have hh : x.n ≤ (x.b + 2) * x.n := by
      simpa using Nat.mul_le_mul_right x.n (show 1 ≤ x.b + 2 by omega)
    exact hp (by dsimp [H, coreWidth]; omega)
  have h1024 : 1024 ≤ 2 ^ H := hp (k := 10) (by dsimp [H, coreWidth]; omega)
  have hg : maxEntry x.G + 2 ≤ 2 ^ H := by
    apply Nat.le_trans _ (hp (k := x.b) (by dsimp [H, coreWidth]; omega))
    simpa [gramBits, Nat.add_comm] using Nat.le_pow_clog (b := 2) (by decide) (2 + maxEntry x.G)
  change _ ≤ 2 ^ (H + 6) - 1 ∧ _ ≤ 2 ^ (H + 6) - 1
  rw [pow_add]
  change _ ≤ 2 ^ H * 64 - 1 ∧ _ ≤ 2 ^ H * 64 - 1
  omega

private theorem copy_fetch {c : Config} {j : ℕ} {i : Instruction}
    (pc : c.pc = pivotCopyAt + j) (h : pivotCopyBlock[j]? = some i) :
    listingProgram[c.pc]? = some i := pc ▸ pivotCopy_placed.fetch h

private theorem copy_index_lt {r i j : ℕ} (hj : j < r) :
    i * r + j < (i + 1) * r := by rw [Nat.add_mul]; omega

private theorem copy_index_le {r i j : ℕ} (hi : i < r) (hj : j ≤ r) :
    i * r + j ≤ r * r := by
  calc
    _ ≤ (i + 1) * r := by rw [Nat.add_mul]; omega
    _ ≤ _ := Nat.mul_le_mul_right _ (by omega)

private theorem copy_address_in {r i j : ℕ} (hi : i < r) (hj : j < r) :
    pivotGramBase + i * r + j ∈ copyCells r := by
  apply Finset.mem_union_right
  apply Finset.mem_Ico.mpr
  have h := copy_index_lt (i := i) hj
  have h' := copy_index_le hi (j := r) (Nat.le_refl r)
  omega

private theorem same_copy_index {r : ℕ} (i j a b : Fin r)
    (e : a.val * r + b.val = i.val * r + j.val) : a = i ∧ b = j := by
  have h (u v : Fin r) (hu : u.val < v.val) :
      u.val * r + (r - 1) < v.val * r := by
    have h' := Nat.mul_le_mul_right r (show u.val + 1 ≤ v.val by omega)
    rw [Nat.add_mul] at h'
    omega
  have ha : a.val = i.val := by
    rcases lt_trichotomy a.val i.val with h₁ | h₂ | h₃
    · have := h a i h₁
      omega
    · exact h₂
    · have := h i a h₃
      omega
  exact ⟨Fin.ext ha, Fin.ext (by rw [ha] at e; omega)⟩

private theorem copied_next {x : Instance} {P : Plan x.t} {c : Config}
    (i j : Fin P.r) (h : Copied x P (i.val * P.r + j.val) c) :
    Copied x P (i.val * P.r + j.val + 1)
      (c.write (pivotGramBase + i.val * P.r + j.val) (x.G (P.row i) (P.row j))) := by
  intro a b hab
  by_cases he : a.val * P.r + b.val = i.val * P.r + j.val
  · obtain ⟨rfl, rfl⟩ := same_copy_index i j a b he
    simp [Config.write]
  · rw [show (c.write _ _).mem _ = c.mem (pivotGramBase + a.val * P.r + b.val) by
        have hne :
            pivotGramBase + a.val * P.r + b.val ≠ pivotGramBase + i.val * P.r + j.val := by omega
        simp [Config.write, hne]]
    exact h a b (by omega)

private theorem CopySource.keep {x : Instance} {P : Plan x.t} {c c' : Config}
    (h : CopySource x P c) (hr : P.r ≤ x.n)
    (hm : ∀ a ∉ copyCells P.r, c'.mem a = c.mem a) :
    CopySource x P c' := by
  have hrs := Nat.mul_le_mul hr hr
  have hbase : pivotGramBase = 128 := rfl
  rcases h with ⟨hRank, hBase, hRows⟩
  refine ⟨(hm _ (copy_mem _ _ (by decide) (Or.inl (by decide)))).trans hRank,
    (hm _ (copy_mem _ _ (by decide) (Or.inl (by decide)))).trans hBase, fun a => ?_⟩
  rw [hm _ (copy_mem _ _ (Or.inr (by simp only [eliminationStart, Nat.mul_assoc]; omega))
    (Or.inr (by simp only [eliminationStart, Nat.mul_assoc]; omega)))]
  exact hRows a

private theorem copied_keep {x : Instance} {P : Plan x.t} {q : ℕ} {c c' : Config}
    (h : Copied x P q c) (he : ∀ a ≥ pivotGramBase, c'.mem a = c.mem a) :
    Copied x P q c' := by
  intro i j hij
  rw [he _ (by omega)]
  exact h i j hij

local macro "copy_fit" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| fits [Reg.rank, Reg.pivotRowsBase, Reg.copyRow, Reg.copyAddress,
    Reg.copyRowOffset, Reg.copyRowIndex, Reg.copyColumn, Reg.copyColumnIndex, Reg.copyEntry,
    offset, offsets, $ts,*])

private theorem copy_cell {x : Instance} {P : Plan x.t}
    (hrn : P.r ≤ x.n) (hrt : P.r ≤ x.t) (i j : Fin P.r) (c : Config)
    (hc : c.pc = PivotCopy.copyCell pivotCopyAt) (hs : CopySource x P c)
    (hi : c.mem copyRow = i.val)
    (hro : c.mem copyRowOffset = ((P.row i).val * x.t : ℕ))
    (hj : c.mem copyColumn = j.val)
    (ha : c.mem copyAddress = (pivotGramBase + i.val * P.r + j.val : ℕ))
    (hf : Copied x P (i.val * P.r + j.val) c) :
    CopyRun x P c fun k c' =>
      k = 6 ∧
      c'.pc = (if j.val + 1 < P.r then PivotCopy.copyCell pivotCopyAt else pivotCopyAt + 12) ∧
      c'.mem copyRow = i.val ∧ c'.mem copyRowOffset = ((P.row i).val * x.t : ℕ) ∧
      c'.mem copyColumn = (j.val + 1 : ℕ) ∧
      c'.mem copyAddress = (pivotGramBase + i.val * P.r + j.val + 1 : ℕ) ∧
      Copied x P (i.val * P.r + j.val + 1) c' ∧
      c'.current = c.current ∧ c'.records = c.records := by
  rcases c with ⟨pc, M, written, records, current⟩
  change pc = pivotCopyAt + 6 at hc
  subst pc
  obtain ⟨hb, hgmax⟩ := pivot_copy_width x
  obtain ⟨hRank, hBase, hRows⟩ := hs
  let V := 2 ^ x.W - 1
  let a := pivotGramBase + i.val * P.r + j.val
  let b := eliminationStart x.n + j.val
  let d := 4 + (P.row i).val * x.t + (P.row j).val
  let v := x.G (P.row i) (P.row j)
  have hab : a < pivotGramBase + P.r * P.r := by
    have := copy_index_lt (i := i.val) j.isLt
    have := copy_index_le i.isLt (j := P.r) (Nat.le_refl _)
    dsimp [a]
    omega
  have hr2 := Nat.mul_le_mul hrn hrn
  have haV : a + 1 ≤ V := by dsimp [V, pivotGramBase] at *; omega
  have ha128 : pivotGramBase ≤ a := by dsimp [a]; omega
  have hbV : b ≤ V := by
    simp only [b, eliminationStart, V, Nat.mul_assoc]
    have := j.isLt
    omega
  have hdV : d ≤ V := by
    have hiT := Nat.mul_le_mul_right x.t (P.row i).isLt.le
    have hjT := (P.row j).isLt
    dsimp [d, V]
    omega
  have hv : -(V : ℤ) ≤ v ∧ v ≤ V := by
    have hv' := (Instructions.entry_le x.G (P.row i) (P.row j)).trans hgmax
    dsimp [V]
    omega
  have hin : x.input d = v := inputArray_gram _ _ _ _ _ _
  have hbmem : M b = (P.row j).val := hRows j
  change M rank = (P.r : ℤ) at hRank
  change M pivotRowsBase = (eliminationStart x.n : ℤ) at hBase
  change M copyColumn = (j.val : ℤ) at hj
  change M copyRowOffset = (((P.row i).val * x.t : ℕ) : ℤ) at hro
  change M copyAddress = (a : ℤ) at ha
  change M copyRow = (i.val : ℤ) at hi
  have hpiv : eliminationStart x.n ≤ V := by
    simp only [eliminationStart, Nat.mul_assoc, V]; omega
  have hbInt : (b : ℤ) ≤ V := by exact_mod_cast hbV
  have hdInt : (d : ℤ) ≤ V := by exact_mod_cast hdV
  have haInt : (a : ℤ) + 1 ≤ V := by exact_mod_cast haV
  have hjV : (j.val : ℤ) + 1 ≤ V := by have := j.isLt; dsimp [V]; omega
  have hri : ((P.row i).val * x.t : ℕ) ≤ V := by
    have := Nat.mul_le_mul_right x.t (P.row i).isLt.le
    dsimp [V]
    omega
  have hrj : (P.row j).val ≤ V := by have := (P.row j).isLt; dsimp [V]; omega
  have hrv : P.r ≤ V := by dsimp [V]; omega
  have h1024 : 1024 ≤ V := by dsimp [V]; omega
  have haMem : a ∈ copyCells P.r := copy_address_in i.isLt j.isLt
  have notReg (s : ℕ) (h : s < 128) : s ≠ a := by dsimp [pivotGramBase] at ha128; omega
  refine Wp.load (a := b) (pivotCopy_placed.fetch (i := 6) rfl)
    (by simp [Address.val, hBase, hj, b]) (by copy_fit [hBase, hj, hbmem]) (by copy_fit []) ?_
  simp only [Config.write]
  refine Wp.loadInput (a := d) (pivotCopy_placed.fetch (i := 7) rfl)
    (by simp [Address.val, hro, hbmem, d]) (by copy_fit [hbmem, hro, hin]) (by copy_fit []) ?_
  simp only [Config.write]
  refine Wp.store (a := a) (pivotCopy_placed.fetch (i := 8) rfl)
    (by simp [Address.val, ha]) (by copy_fit [ha, hin]) haMem ?_
  simp only [Config.write, Operand.val_memory, Function.update_self, hin]
  have na25 : (25 : ℕ) ≠ a := notReg 25 (by decide)
  have na28 : (28 : ℕ) ≠ a := notReg 28 (by decide)
  have na78 : (78 : ℕ) ≠ a := notReg 78 (by decide)
  refine Wp.compute (v := (a : ℤ) + 1) (pivotCopy_placed.fetch (i := 9) rfl)
    (by simpa [ArithOp.apply, na25] using ha) (by copy_fit [ha, na25]) (by copy_fit []) ?_
  simp only [Config.write]
  refine Wp.compute (v := (j.val : ℤ) + 1) (pivotCopy_placed.fetch (i := 10) rfl)
    (by simpa [ArithOp.apply, na28] using hj) (by copy_fit [hj, na28]) (by copy_fit []) ?_
  simp only [Config.write]
  have hlabel : PivotCopy.copyCell pivotCopyAt ≤ 1024 := by rw [pivotCopyAt_eq]; decide
  refine Wp.jumpIf (pivotCopy_placed.fetch (i := 11) rfl)
    (by copy_fit [na78, hRank]) ?_
  apply Wp.done
  have hcmp : ((j.val : ℤ) + 1 < (P.r : ℤ)) ↔ j.val + 1 < P.r := by omega
  refine ⟨rfl, ?_, ?_, ?_, rfl, ?_, ?_, rfl, rfl⟩
  · simp [Comparison.holds, na78, hRank, hcmp]
  · have na24 : (24 : ℕ) ≠ a := notReg 24 (by decide)
    simp [na24, hi]
  · have na27 : (27 : ℕ) ≠ a := notReg 27 (by decide)
    simp [na27, hro]
  · simp [a]
  · apply copied_keep (copied_next i j hf)
    intro b hb'
    have h25 : b ≠ 25 := by change 128 ≤ b at hb'; omega
    have h28 : b ≠ 28 := by change 128 ≤ b at hb'; omega
    have h29 : b ≠ 29 := by change 128 ≤ b at hb'; omega
    have h30 : b ≠ 30 := by change 128 ≤ b at hb'; omega
    change Function.update (Function.update (Function.update
        (Function.update (Function.update M 29 (M _)) 30 v) a v) 25 _) 28 _ b =
      Function.update M a v b
    rw [Function.update_of_ne h28, Function.update_of_ne h25]
    by_cases hba : b = a
    · subst b
      simp only [Function.update_self]
    · rw [Function.update_of_ne hba, Function.update_of_ne hba, Function.update_of_ne h30,
        Function.update_of_ne h29]

private theorem copy_row_cells {x : Instance} {P : Plan x.t}
    (hrn : P.r ≤ x.n) (hrt : P.r ≤ x.t) (i j : Fin P.r) (c : Config)
    (hc : c.pc = PivotCopy.copyCell pivotCopyAt) (hs : CopySource x P c)
    (hi : c.mem copyRow = i.val) (hro : c.mem copyRowOffset = ((P.row i).val * x.t : ℕ))
    (hj : c.mem copyColumn = j.val)
    (ha : c.mem copyAddress = (pivotGramBase + i.val * P.r + j.val : ℕ))
    (hf : Copied x P (i.val * P.r + j.val) c) :
    CopyRun x P c fun k c' =>
      k ≤ 6 * (P.r - j.val) ∧ c'.pc = pivotCopyAt + 12 ∧
      c'.mem copyRow = i.val ∧ c'.mem copyAddress = (pivotGramBase + (i.val + 1) * P.r : ℕ) ∧
      Copied x P ((i.val + 1) * P.r) c' ∧ c'.current = c.current ∧ c'.records = c.records := by
  obtain ⟨k, b, run, rfl, hpc, hrow, hrowoff, hcol, hadd, hfill, hcur, hrec⟩ :=
    copy_cell hrn hrt i j c hc hs hi hro hj ha hf
  have hkeep := run.agrees 6 (Nat.le_refl _)
  rw [run.iterate] at hkeep
  have source := hs.keep hrn (fun _ => keep_mem hkeep)
  by_cases hnext : j.val + 1 < P.r
  · rw [ite_eq_left hnext] at hpc
    let j' : Fin P.r := ⟨j.val + 1, hnext⟩
    have hadd' : b.mem copyAddress = (pivotGramBase + i.val * P.r + j'.val : ℕ) := by
      rw [hadd]; congr 1
    obtain ⟨k', c', run', htime, hpc', hrow', hadd', hfill', hcur', hrec'⟩ :=
      copy_row_cells hrn hrt i j' b hpc source hrow hrowoff hcol hadd'
        (by simpa [j', Nat.add_assoc] using hfill)
    refine ⟨6 + k', c', run.trans run', ?_, hpc', hrow', hadd', hfill',
      hcur'.trans hcur, hrec'.trans hrec⟩
    have hj' : j'.val = j.val + 1 := rfl
    omega
  · rw [ite_eq_right hnext] at hpc
    have he : i.val * P.r + j.val + 1 = (i.val + 1) * P.r := by
      have := j.isLt
      rw [Nat.add_mul]
      omega
    refine ⟨6, b, run, by have := j.isLt; omega, hpc, hrow, ?_, he ▸ hfill, hcur, hrec⟩
    rw [hadd, ← he]
    congr 1
    omega
termination_by P.r - j.val
decreasing_by omega

private theorem copy_row_start {x : Instance} {P : Plan x.t}
    (hrt : P.r ≤ x.t) (i : Fin P.r) (c : Config)
    (hc : c.pc = PivotCopy.copyNextRow pivotCopyAt) (hs : CopySource x P c)
    (hi : c.mem copyRow = i.val) (ha : c.mem copyAddress = (pivotGramBase + i.val * P.r : ℕ))
    (hf : Copied x P (i.val * P.r) c) :
    CopyRun x P c fun k c' =>
      k = 3 ∧ c'.pc = PivotCopy.copyCell pivotCopyAt ∧ c'.mem copyRow = i.val ∧
      c'.mem copyRowOffset = ((P.row i).val * x.t : ℕ) ∧ c'.mem copyColumn = 0 ∧
      c'.mem copyAddress = (pivotGramBase + i.val * P.r : ℕ) ∧
      Copied x P (i.val * P.r) c' ∧ c'.current = c.current ∧ c'.records = c.records := by
  rcases c with ⟨pc, M, written, records, current⟩
  change pc = pivotCopyAt + 3 at hc
  subst pc
  let a := eliminationStart x.n + i.val
  have hb := (pivot_copy_width x).1
  have h1024 : 1024 ≤ 2 ^ x.W - 1 := by omega
  have ht : x.t ≤ 2 ^ x.W - 1 := by omega
  have hri := (P.row i).isLt
  have hi' := i.isLt
  have ha' : a ≤ 2 ^ x.W - 1 := by simp only [a, eliminationStart, Nat.mul_assoc]; omega
  have hb' : eliminationStart x.n ≤ 2 ^ x.W - 1 := by
    simp only [eliminationStart, Nat.mul_assoc]; omega
  have hprod : (P.row i).val * x.t ≤ 2 ^ x.W - 1 := by
    have := Nat.mul_le_mul_right x.t hri.le
    omega
  obtain ⟨_, hBase, hRows⟩ := hs
  have hm : M a = (P.row i).val := hRows i
  change M pivotRowsBase = (eliminationStart x.n : ℤ) at hBase
  change M copyRow = (i.val : ℤ) at hi
  change M copyAddress = (pivotGramBase + i.val * P.r : ℕ) at ha
  have hinput : x.input 0 = (x.t : ℤ) := rfl
  refine Wp.load (a := a) (pivotCopy_placed.fetch (i := 3) rfl)
    (by simp [Address.val, hBase, hi, a]) (by copy_fit [hBase, hi, hm]) (by copy_fit []) ?_
  simp only [Config.write]
  refine Wp.compute (v := ((P.row i).val * x.t : ℕ)) (pivotCopy_placed.fetch (i := 4) rfl)
    (by simp [ArithOp.apply, hm, hinput])
    (by copy_fit [hm, hinput, Nat.cast_mul]) (by copy_fit []) ?_
  refine Wp.assign (pivotCopy_placed.fetch (i := 5) rfl) (by copy_fit []) (by copy_fit []) ?_
  apply Wp.done
  refine ⟨rfl, rfl, ?_, ?_, ?_, ?_, ?_, rfl, rfl⟩
  · simpa [Config.write] using hi
  · simp [Config.write]
  · simp [Config.write]
  · simpa [Config.write] using ha
  · apply copied_keep hf
    intro b hb
    have h26 : b ≠ 26 := by change 128 ≤ b at hb; omega
    have h27 : b ≠ 27 := by change 128 ≤ b at hb; omega
    have h28 : b ≠ 28 := by change 128 ≤ b at hb; omega
    change Function.update (Function.update (Function.update M 26 (M a)) 27 _) 28 0 b = M b
    simp [h26, h27, h28]

private theorem copy_row_end {x : Instance} {P : Plan x.t}
    (hrn : P.r ≤ x.n) (i : Fin P.r) (c : Config)
    (hc : c.pc = pivotCopyAt + 12) (hs : CopySource x P c) (hi : c.mem copyRow = i.val)
    (ha : c.mem copyAddress = (pivotGramBase + (i.val + 1) * P.r : ℕ))
    (hf : Copied x P ((i.val + 1) * P.r) c) :
    CopyRun x P c fun k c' =>
      k = 2 ∧
      c'.pc = (if i.val + 1 < P.r then PivotCopy.copyNextRow pivotCopyAt
        else PivotCopy.done pivotCopyAt) ∧
      c'.mem copyRow = (i.val + 1 : ℕ) ∧
      c'.mem copyAddress = (pivotGramBase + (i.val + 1) * P.r : ℕ) ∧
      Copied x P ((i.val + 1) * P.r) c' ∧ c'.current = c.current ∧ c'.records = c.records := by
  rcases c with ⟨pc, M, written, records, current⟩
  change pc = pivotCopyAt + 12 at hc
  subst pc
  have hb := (pivot_copy_width x).1
  have h1024 : 1024 ≤ 2 ^ x.W - 1 := by omega
  have hi' := i.isLt
  have hRank : M rank = (P.r : ℤ) := hs.1
  change M copyRow = (i.val : ℤ) at hi
  change M copyAddress = (pivotGramBase + (i.val + 1) * P.r : ℕ) at ha
  have hcmp : ((i.val : ℤ) + 1 < (P.r : ℤ)) ↔ i.val + 1 < P.r := by omega
  refine Wp.compute (v := (i.val : ℤ) + 1) (pivotCopy_placed.fetch (i := 12) rfl)
    (by simp [ArithOp.apply, hi]) (by copy_fit [hi]) (by copy_fit []) ?_
  simp only [Config.write]
  have hlabel : PivotCopy.copyNextRow pivotCopyAt ≤ 1024 := by rw [pivotCopyAt_eq]; decide
  refine Wp.jumpIf (pivotCopy_placed.fetch (i := 13) rfl) (by copy_fit [hRank]) ?_
  apply Wp.done
  refine ⟨rfl, by simp [Comparison.holds, hRank, hcmp], by simp, by simpa using ha, ?_, rfl, rfl⟩
  apply copied_keep hf
  intro b hb
  have h24 : b ≠ 24 := by change 128 ≤ b at hb; omega
  change Function.update M 24 _ b = M b
  simp [h24]

private theorem copy_rows {x : Instance} {P : Plan x.t} (hrn : P.r ≤ x.n)
    (hrt : P.r ≤ x.t) (i : Fin P.r) (c : Config)
    (hc : c.pc = PivotCopy.copyNextRow pivotCopyAt) (hs : CopySource x P c)
    (hi : c.mem copyRow = i.val) (ha : c.mem copyAddress = (pivotGramBase + i.val * P.r : ℕ))
    (hf : Copied x P (i.val * P.r) c) :
    CopyRun x P c fun k c' =>
      k ≤ (6 * P.r + 5) * (P.r - i.val) ∧ c'.pc = PivotCopy.done pivotCopyAt ∧
      HoldsPivotGram P c' ∧ c'.current = c.current ∧ c'.records = c.records := by
  obtain ⟨k₁, b, run₁, rfl, hb, hbi, hbr, hbc, hba, hbf, hbcur, hbrec⟩ :=
    copy_row_start hrt i c hc hs hi ha hf
  have hag₁ := run₁.agrees 3 (Nat.le_refl _)
  rw [run₁.iterate] at hag₁
  have hs₁ := hs.keep hrn (fun _ => keep_mem hag₁)
  let j : Fin P.r := ⟨0, by have := i.isLt; omega⟩
  obtain ⟨k₂, d, run₂, ht₂, hdp, hdi, hda, hdf, hdcur, hdrec⟩ :=
    copy_row_cells hrn hrt i j b hb hs₁ hbi hbr hbc hba hbf
  have hrun := run₁.trans run₂
  have hag₂ := hrun.agrees (3 + k₂) (Nat.le_refl _)
  rw [hrun.iterate] at hag₂
  have hs₂ := hs.keep hrn (fun _ => keep_mem hag₂)
  obtain ⟨k₃, e, run₃, rfl, hep, hei, hea, hef, hecur, herec⟩ :=
    copy_row_end hrn i d hdp hs₂ hdi hda hdf
  have run := hrun.trans run₃
  have htime : 3 + k₂ + 2 ≤ 6 * P.r + 5 := by
    change k₂ ≤ 6 * (P.r - 0) at ht₂
    omega
  have hn : P.r - i.val = (P.r - (i.val + 1)) + 1 := by
    have := i.isLt
    omega
  by_cases hnext : i.val + 1 < P.r
  · rw [ite_eq_left hnext] at hep
    let i' : Fin P.r := ⟨i.val + 1, hnext⟩
    have hag := run.agrees _ (Nat.le_refl _)
    rw [run.iterate] at hag
    have hs' := hs.keep hrn (fun _ => keep_mem hag)
    obtain ⟨k', c', run', ht', hp', hg', hcur', hrec'⟩ :=
      copy_rows hrn hrt i' e hep hs' hei hea hef
    refine ⟨_, c', run.trans run', ?_, hp', hg',
      hcur'.trans (hecur.trans (hdcur.trans hbcur)), hrec'.trans (herec.trans (hdrec.trans hbrec))⟩
    rw [hn, Nat.mul_add, Nat.mul_one]
    exact (Nat.add_le_add htime ht').trans_eq (Nat.add_comm _ _)
  · rw [ite_eq_right hnext] at hep
    have he : i.val + 1 = P.r := by have := i.isLt; omega
    refine ⟨_, e, run, ?_, hep, ?_,
      hecur.trans (hdcur.trans hbcur), herec.trans (hdrec.trans hbrec)⟩
    · simpa [hn, he] using htime
    · rw [he] at hef
      intro a b
      rw [Nat.mul_comm P.r a.val]
      apply hef
      exact (copy_index_lt (i := a.val) b.isLt).trans_le
        (Nat.mul_le_mul_right _ a.isLt)
termination_by P.r - i.val
decreasing_by omega

private theorem copy_finish {x : Instance} {P : Plan x.t} (c : Config)
    (hc : c.pc = PivotCopy.done pivotCopyAt) (hG : HoldsPivotGram P c) :
    CopyRun x P c fun k c' => k = 1 ∧ c'.pc = pivotSetupAt ∧
      HoldsPivotGram P c' ∧ c'.current = c.current ∧ c'.records = c.records := by
  have h1024 : 1024 ≤ 2 ^ x.W - 1 := by have := (pivot_copy_width x).1; omega
  have hlabel : pivotSetupAt ≤ 1024 := by rw [pivotSetupAt_eq]; decide
  refine Wp.jump (copy_fetch hc (j := 14) rfl) (by omega) ?_
  exact Wp.done ⟨rfl, rfl, hG, rfl, rfl⟩

private theorem copy_start {x : Instance} {P : Plan x.t} (c : Config)
    (hc : c.pc = pivotCopyAt) (hs : CopySource x P c) (hrn : P.r ≤ x.n) :
    CopyRun x P c fun k c' => k = 3 ∧
      c'.pc = (if P.r = 0 then PivotCopy.done pivotCopyAt else PivotCopy.copyNextRow pivotCopyAt) ∧
      c'.mem copyRow = 0 ∧ c'.mem copyAddress = (pivotGramBase : ℤ) ∧
      c'.current = c.current ∧ c'.records = c.records := by
  rcases c with ⟨pc, M, written, records, current⟩
  change pc = pivotCopyAt at hc
  subst pc
  have hb := (pivot_copy_width x).1
  have h1024 : 1024 ≤ 2 ^ x.W - 1 := by omega
  have hlabel : PivotCopy.done pivotCopyAt ≤ 1024 := by rw [pivotCopyAt_eq]; decide
  have hRank : M rank = (P.r : ℤ) := hs.1
  have hr : P.r ≤ 2 ^ x.W - 1 := by omega
  refine Wp.assign (by simpa using pivotCopy_placed.fetch (i := 0) rfl)
    (by copy_fit []) (by copy_fit []) ?_
  simp only [Config.write]
  refine Wp.assign (pivotCopy_placed.fetch (i := 1) rfl)
    (by copy_fit [pivotGramBase]) (by copy_fit []) ?_
  simp only [Config.write]
  refine Wp.jumpIf (pivotCopy_placed.fetch (i := 2) rfl) (by copy_fit [hRank]) ?_
  apply Wp.done
  refine ⟨rfl, ?_, by simp, by simp, rfl, rfl⟩
  simp [Comparison.holds, hRank]

private theorem copy_run {x : Instance} {P : Plan x.t} (hrn : P.r ≤ x.n) (hrt : P.r ≤ x.t)
    (c : Config) (hc : c.pc = pivotCopyAt) (hs : CopySource x P c) :
    CopyRun x P c fun k c' => k ≤ 4 + (6 * P.r + 5) * P.r ∧ c'.pc = pivotSetupAt ∧
      HoldsPivotGram P c' ∧ c'.current = c.current ∧ c'.records = c.records := by
  obtain ⟨k₁, b, run₁, rfl, hbp, hbr, hba, hbcur, hbrec⟩ := copy_start c hc hs hrn
  have hbkeep := run₁.agrees _ (Nat.le_refl _)
  rw [run₁.iterate] at hbkeep
  have hs' := hs.keep hrn (fun _ => keep_mem hbkeep)
  by_cases hz : P.r = 0
  · rw [ite_eq_left hz] at hbp
    have hGram : HoldsPivotGram P b := by
      intro i
      have := i.isLt
      omega
    obtain ⟨k₂, d, run₂, rfl, hdp, hdg, hdcur, hdrec⟩ := copy_finish b hbp hGram
    exact ⟨_, d, run₁.trans run₂, by omega, hdp, hdg, hdcur.trans hbcur, hdrec.trans hbrec⟩
  · rw [ite_eq_right hz] at hbp
    let i : Fin P.r := ⟨0, Nat.pos_of_ne_zero hz⟩
    have hf : Copied x P (i.val * P.r) b := by intro a j h; simp [i] at h
    obtain ⟨k₂, d, run₂, ht, hdp, hdg, hdcur, hdrec⟩ :=
      copy_rows hrn hrt i b hbp hs' hbr (by simpa [i] using hba) hf
    obtain ⟨k₃, e, run₃, rfl, hep, heg, hecur, herec⟩ := copy_finish d hdp hdg
    have ht' : k₂ ≤ (6 * P.r + 5) * P.r := by simpa [i] using ht
    exact ⟨_, e, (run₁.trans run₂).trans run₃, by omega, hep, heg,
      hecur.trans (hdcur.trans hbcur), herec.trans (hdrec.trans hbrec)⟩

private theorem copy_post {x : Instance} {P : Plan x.t} {c c' : Config} {V : ℕ}
    (hr : P.r ≤ x.n) (h : Agrees (copyCells P.r) V c c')
    (he : EliminationState x c) (hp : planCells.Holds P c.mem) :
    EliminationState x c' ∧ planCells.Holds P c'.mem := by
  have h0 (a : ℕ) (h₁ : a < 24 ∨ 31 ≤ a) (h₂ : a < 128) : c'.mem a = c.mem a :=
    keep_mem h (copy_mem _ _ h₁ (Or.inl h₂))
  have keepAbove (a : ℕ) (ha : eliminationStart x.n ≤ a) : c'.mem a = c.mem a := by
    have hrs := Nat.mul_le_mul hr hr
    have hbase : pivotGramBase = 128 := rfl
    simp only [eliminationStart, Nat.mul_assoc] at ha
    exact keep_mem h (copy_mem _ _ (Or.inr (by omega)) (Or.inr (by omega)))
  have hState : EliminationState x c' := by
    unfold EliminationState FirstSetupState at he ⊢
    simpa only [h0 maximumEntry (by decide) (by decide), h0 maxDiagonal (by decide) (by decide),
      h0 Reg.nonnegative (by decide) (by decide), h0 entryLimit (by decide) (by decide),
      h0 gramBitCount (by decide) (by decide), h0 coefficientBits (by decide) (by decide),
      h0 positiveCap (by decide) (by decide), h0 negativeCap (by decide) (by decide),
      h0 gramCells (by decide) (by decide), h0 pivotRowsBase (by decide) (by decide),
      h0 firstTableBase (by decide) (by decide), h0 secondTableBase (by decide) (by decide),
      h0 termsBase (by decide) (by decide), h0 coefficientsBase (by decide) (by decide),
      h0 candidateBase (by decide) (by decide), h0 fullStackBase (by decide) (by decide)] using he
  refine ⟨hState, ?_⟩
  simp only [PlanCells.Holds, planCells, h0 rank (by decide) (by decide),
    h0 denominator (by decide) (by decide), h0 pivotRowsBase (by decide) (by decide),
    h0 coefficientsBase (by decide) (by decide)] at hp ⊢
  refine ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, ?_, ?_⟩
  · intro a
    rw [keepAbove _ (by rw [he.2.2.2.2.2.2.1, Int.toNat_natCast]; omega)]
    exact hp.2.2.2.2.1 a
  · intro i a
    have hcoef : c.mem coefficientsBase =
        ((eliminationStart x.n + 2 * x.t + 4 * x.t * x.t : ℕ) : ℤ) := by
      push_cast
      exact he.2.2.2.2.2.2.2.2.2.2.1
    rw [keepAbove _ (by rw [hcoef, Int.toNat_natCast]; omega)]
    exact hp.2.2.2.2.2 i a

/-- The pivot copy stores the principal submatrix in row order and retains the plan. -/
theorem pivotCopy_contract : PivotCopyContract := by
  intro x P c hc hcert he hp hspace
  have hrn := hcert.2.1
  have hrt : P.r ≤ x.t := by simpa using Fintype.card_le_of_injective P.row hcert.2.2.1
  obtain ⟨k, c', run, htime, hpc, hGram, hcurrent, hrecords⟩ :=
    copy_run hrn hrt c hc (pivot_source he hp)
  have hcard : (copyCells P.r).card ≤ P.r * P.r + 12 := by
    refine (Finset.card_union_le _ _).trans ?_
    simp only [Nat.card_Ico]
    omega
  have hbits := bits_pow_sub_one (W := x.W)
  have hlimit : space x.input x.size c +
      (copyCells P.r).card * (bits ((2 ^ x.W - 1 : ℕ) : ℤ) + 1) ≤
      eliminationSpaceLimit x + pivotCopySpace P.r x.W :=
    Nat.add_le_add hspace (Nat.mul_le_mul hcard (by omega))
  have hrun := run.within (size := x.size) hlimit
  have hk : k ≤ 16 * P.r * P.r + 8 * P.r + 32 := by
    calc
      _ ≤ 4 + (6 * P.r + 5) * P.r := htime
      _ ≤ _ := by ring_nf; omega
  have htime' : k * (bits ((2 ^ x.W - 1 : ℕ) : ℤ) + 1) ^ 2 ≤ pivotCopyTime P.r x.W :=
    Nat.mul_le_mul hk (Nat.pow_le_pow_left (by omega) _)
  have hag := run.agrees k (Nat.le_refl _)
  rw [run.iterate] at hag
  obtain ⟨he', hp'⟩ := copy_post hrn hag he hp
  exact ⟨k, c', ⟨hrun.reach, hrun.defined, hrun.time_le.trans htime', hrun.space_le⟩,
    hpc, he', hp', hGram, hcurrent, hrecords⟩

end HadamardCount.Listing.Machine
