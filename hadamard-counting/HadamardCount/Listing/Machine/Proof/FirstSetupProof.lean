/-
Copyright (c) 2026 Benedek Blackthorn. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HadamardCount.Listing.Machine.Contracts
import HadamardCount.Listing.Machine.Input
import HadamardCount.Listing.Machine.Tactic

/-!
# Input setup

The first setup scans the input Gram matrix and its diagonal, clips the entry bound
and reaches elimination or halt. Only the first comparison with the bound can be wide.
-/

public section

namespace HadamardCount.Listing.Machine

open Code Instructions

namespace SetupProof

/-- The largest value in the first `k` positions, including zero. -/
@[expose]
def prefixMax (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => max (prefixMax f k) (f k)

theorem prefixMax_le {f : ℕ → ℕ} {k M : ℕ} :
    prefixMax f k ≤ M ↔ ∀ i < k, f i ≤ M := by
  induction k with
  | zero => simp [prefixMax]
  | succ k ih => rw [prefixMax, max_le_iff, ih, Nat.forall_lt_succ_right]

theorem prefixMax_fin {m : ℕ} (f : ℕ → ℕ) (g : Fin m → ℕ)
    (h : ∀ i : Fin m, f i.val = g i) : prefixMax f m = Finset.univ.sup g := by
  apply le_antisymm
  · apply prefixMax_le.mpr
    intro i hi
    rw [h (⟨i, hi⟩ : Fin m)]
    exact Finset.le_sup (Finset.mem_univ (⟨i, hi⟩ : Fin m))
  · apply Finset.sup_le
    intro i _
    rw [← h i]
    exact prefixMax_le.mp le_rfl i.val i.isLt

/-- The maximum of zero and the diagonal entries in the first `k` rows. -/
abbrev diagonalMax {m : ℕ} (G : ZMat m m) (k : ℕ) :=
  prefixMax (fun i => (Setup.cell G i i).toNat) k

theorem diagonalMax_eq {m : ℕ} (G : ZMat m m) : diagonalMax G m = maxDiag G :=
  prefixMax_fin _ _ fun i => by rw [Setup.cell_val]

theorem cell_magnitude_le {m : ℕ} (G : ZMat m m) (i j : ℕ) :
    (Setup.cell G i j).natAbs ≤ maxEntry G := by
  unfold Setup.cell
  split
  · split
    · exact entry_le G _ _
    · exact Nat.zero_le _
  · exact Nat.zero_le _

theorem diagonalMax_le {m : ℕ} (G : ZMat m m) (k : ℕ) :
    diagonalMax G k ≤ maxEntry G := by
  apply prefixMax_le.mpr
  intro i _
  have h := cell_magnitude_le G i i
  omega

theorem cast_max_diagonal (a : ℕ) (z : ℤ) :
    (↑(max a z.toNat) : ℤ) = max (a : ℤ) z := by
  rw [Nat.cast_max]
  omega

/-- The range of ordinary operands in a setup at the meter's word width. -/
abbrev valueBound (m n b : ℕ) : ℕ := 2 ^ wordBits m n b - 1

theorem valueBound_bits (m n b : ℕ) : bits (valueBound m n b : ℕ) ≤ wordBits m n b := by
  have hp : 0 < (2 : ℕ) ^ wordBits m n b := by positivity
  change (2 ^ wordBits m n b - 1 : ℕ).size ≤ wordBits m n b
  rw [Nat.size_le]
  omega

theorem magnitude_le_valueBound {m : ℕ} (G : ZMat m m) (n : ℕ) :
    maxEntry G ≤ valueBound m n (gramBits G) := by
  have h := limit_le_pow_width (n := n) (E := 0) G (Nat.zero_le _)
  have hw : (2 : ℕ) ^ (wordBits m n (gramBits G) - 1) ≤ 2 ^ wordBits m n (gramBits G) :=
    Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (Nat.sub_le _ _)
  unfold Instructions.limit at h
  unfold valueBound
  omega

theorem cursor_le_valueBound (m n b : ℕ) :
    128 + m * (m + 1) ≤ valueBound m n b := by
  have hm : m + 1 ≤ 2 ^ m := Nat.lt_two_pow_self
  have hh : m * (m + 1) ≤ 2 ^ (2 * m) := by
    rw [show 2 * m = m + m by omega, pow_add]
    exact Nat.mul_le_mul (by omega) hm
  have hsmall : (128 : ℕ) ≤ 2 ^ (2 * m + 7) :=
    Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (by omega : 7 ≤ 2 * m + 7)
  have hlarge : (2 : ℕ) ^ (2 * m) ≤ 2 ^ (2 * m + 7) :=
    Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (by omega)
  have hwide : (2 : ℕ) ^ (2 * m + 9) ≤ 2 ^ wordBits m n b :=
    Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (by unfold wordBits coreWidth; omega)
  rw [show 2 * m + 9 = (2 * m + 7) + 2 by omega, pow_add] at hwide
  unfold valueBound
  omega

theorem labels_le_valueBound (m n b : ℕ) : 1024 ≤ valueBound m n b := by
  have h : (2 : ℕ) ^ 11 ≤ 2 ^ wordBits m n b :=
    Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (by unfold wordBits coreWidth; omega)
  change 2048 ≤ _ at h
  unfold valueBound
  omega

theorem dimension_le_valueBound (m n b : ℕ) : n ≤ valueBound m n b := by
  have h : (2 : ℕ) ^ n ≤ 2 ^ wordBits m n b :=
    Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (by unfold wordBits coreWidth; omega)
  have hn : n < 2 ^ n := Nat.lt_two_pow_self
  unfold valueBound
  omega

theorem bits_bound (B : ℕ) : bits (B : ℤ) ≤ boundBits (some B) := by
  have h := Nat.le_pow_clog (b := 2) (by decide) (2 + B)
  change B.size ≤ Nat.clog 2 (2 + B)
  rw [Nat.size_le]
  omega

theorem prepare_spent {m : ℕ} (n : ℕ) (D : Alphabet) (B : Option ℕ) (G : ZMat m m) :
    (Setup.prepare n D B G).spent =
      (10 * m * m + 14 * m + 4 * n + 20) * (wordBits m n (gramBits G) + 1) ^ 2 +
        4 * boundTerm B := by
  have hg : (Setup.dense G).ops = m * (m * 10 + 4) := by
    unfold Setup.dense
    rw [Setup.collect_ops m _ _ (m * 10)]
    · simp [Setup.empty]
    · intro i
      rw [Setup.collect_ops m _ _ 6 (fun _ => rfl)]
      simp [Setup.empty]
  have hd : (Setup.diagonal G).ops = m * 10 := by
    unfold Setup.diagonal
    rw [Setup.collect_ops m _ _ 6 (fun _ => rfl)]
    simp [Setup.empty]
  have hv : (Setup.dense G).value = maxEntry G := Setup.prepare_maxEntry n D B G
  cases B <;> simp only [Setup.prepare, hg, hd, hv, Setup.power_ops, Nat.zero_add,
    gramBits, boundTerm, Option.isSome_none, Option.isSome_some, Bool.false_eq_true,
    ↓reduceIte, Option.elim, Nat.mul_zero] <;> ring

theorem prepare_space {m : ℕ} (n : ℕ) (D : Alphabet) (B : Option ℕ) (G : ZMat m m) :
    (Setup.prepare n D B G).space =
      (20 + m * m + 2 * m + n) * (wordBits m n (gramBits G) + 1) + boundBits B := by
  have hg : (Setup.dense G).value = maxEntry G := Setup.prepare_maxEntry n D B G
  simp only [Setup.prepare, hg, gramBits]

end SetupProof

namespace FirstSetupProof

open SetupProof

private abbrev V (x : Instance) := valueBound x.t x.n x.b
private abbrev prefixCells : Finset ℕ := Finset.range 9
private abbrev boundCells : Finset ℕ := {9}
private abbrev Before (x : Instance) := Wp listingProgram x.input (V x) prefixCells
private abbrev After (x : Instance) := Wp listingProgram x.input (V x) boundCells

private theorem fetch {i : ℕ} {ins : Instruction} (h : firstSetupBlock[i]? = some ins) :
    listingProgram[i]? = some ins :=
  by simpa only [firstSetupAt, Nat.zero_add] using firstSetup_placed.fetch h


local syntax "first_fits" (" [" Lean.Parser.Tactic.simpLemma,* "]")? : tactic
local syntax "first_cond" (" [" Lean.Parser.Tactic.simpLemma,* "]")? : tactic
local syntax "first_step " num (" [" Lean.Parser.Tactic.simpLemma,* "]")? : tactic

local macro_rules
  | `(tactic| first_fits [$ts,*]) => `(tactic| fits [Reg.maximumEntry, Reg.maxDiagonal,
      Reg.nonnegative, Reg.row, Reg.rowAddress, Reg.column, Reg.entry, Reg.diagonalAddress,
      Reg.diagonalStride, Reg.entryLimit, firstSetupAt, eliminationAt, FirstSetup.scanRow,
      FirstSetup.scanEntry, FirstSetup.entryMagnitude, FirstSetup.nextEntry,
      FirstSetup.scanDiagonal, FirstSetup.checkMaxDiagonal, FirstSetup.nextDiagonal,
      FirstSetup.clipBound, FirstSetup.useBound, FirstSetup.infiniteBound,
      FirstSetup.clipAlphabet, FirstSetup.checkDiagonal, FirstSetup.halt, Config.init,
      prefixCells, boundCells, $ts,*])
  | `(tactic| first_fits) => `(tactic| first_fits [])

local macro_rules
  | `(tactic| first_cond [$ts,*]) => `(tactic| cond [Reg.maximumEntry, Reg.maxDiagonal,
      Reg.nonnegative, Reg.row, Reg.rowAddress, Reg.column, Reg.entry, Reg.diagonalAddress,
      Reg.diagonalStride, Reg.entryLimit, $ts,*])
  | `(tactic| first_cond) => `(tactic| first_cond [])

local macro_rules
  | `(tactic| first_step $i [$ts,*]) => `(tactic| ram_step (fetch := fetch (i := $i) rfl)
      [Reg.maximumEntry, Reg.maxDiagonal, Reg.nonnegative, Reg.row, Reg.rowAddress,
       Reg.column, Reg.entry, Reg.diagonalAddress, Reg.diagonalStride, Reg.entryLimit,
       firstSetupAt, eliminationAt, FirstSetup.scanRow, FirstSetup.scanEntry,
       FirstSetup.entryMagnitude, FirstSetup.nextEntry, FirstSetup.scanDiagonal,
       FirstSetup.checkMaxDiagonal, FirstSetup.nextDiagonal, FirstSetup.clipBound,
       FirstSetup.useBound, FirstSetup.infiniteBound, FirstSetup.clipAlphabet,
       FirstSetup.checkDiagonal, FirstSetup.halt, Config.init, prefixCells, boundCells, $ts,*])
  | `(tactic| first_step $i) => `(tactic| first_step $i [])

private abbrev entryMagnitude (x : Instance) (i j : ℕ) := (Setup.cell x.G i j).natAbs
private abbrev rowMax (x : Instance) (i : ℕ) := prefixMax (entryMagnitude x i) x.t
private abbrev denseMax (x : Instance) (i j : ℕ) :=
  max (prefixMax (rowMax x) i) (prefixMax (entryMagnitude x i) j)

private theorem denseMax_le (x : Instance) (i j : ℕ) : denseMax x i j ≤ maxEntry x.G := by
  refine max_le (prefixMax_le.mpr fun a _ => ?_) (prefixMax_le.mpr fun b _ => ?_)
  · exact prefixMax_le.mpr fun b _ => cell_magnitude_le x.G a b
  · exact cell_magnitude_le x.G i b

private theorem denseMax_next (x : Instance) (i j : ℕ) :
    denseMax x i (j + 1) = max (denseMax x i j) (entryMagnitude x i j) := by
  exact (max_assoc _ _ _).symm

private theorem denseMax_row (x : Instance) (i : ℕ) :
    denseMax x i x.t = denseMax x (i + 1) 0 := by
  change max (prefixMax (rowMax x) i) (rowMax x i) = max (max _ _) 0
  rw [Nat.max_zero]

private theorem denseMax_eq (x : Instance) : denseMax x x.t 0 = maxEntry x.G := by
  change max (prefixMax (rowMax x) x.t) 0 = _
  rw [Nat.max_zero]
  apply prefixMax_fin
  intro i
  exact prefixMax_fin _ _ fun j => congrArg Int.natAbs (Setup.cell_val x.G i j)

private theorem input_cell (x : Instance) (i j : ℕ) (hi : i < x.t) (hj : j < x.t) :
    x.input (4 + i * x.t + j) = Setup.cell x.G i j := by
  rw [show Setup.cell x.G i j = x.G ⟨i,hi⟩ ⟨j,hj⟩ from Setup.cell_val x.G ⟨i,hi⟩ ⟨j,hj⟩]
  exact inputArray_gram x.n x.D x.B x.G ⟨i,hi⟩ ⟨j,hj⟩

private theorem scan_entry (x : Instance) (i j : ℕ) (hi : i < x.t) (hj : j < x.t)
    (c : Config) (hpc : c.pc = 7) (hr : c.mem 4 = (4 + i * x.t : ℕ))
    (hc : c.mem 5 = j) (hg : c.mem 0 = denseMax x i j) :
    Before x c fun k c' =>
      k ≤ 7 ∧ c'.pc = (if j + 1 < x.t then 7 else 14) ∧
        c'.mem 0 = denseMax x i (j + 1) ∧ c'.mem 4 = c.mem 4 ∧
        c'.mem 5 = (j + 1 : ℕ) ∧ c'.mem 3 = c.mem 3 ∧
        c'.mem 1 = c.mem 1 ∧ c'.mem 2 = c.mem 2 ∧
        c'.current = c.current ∧ c'.records = c.records := by
  obtain ⟨pc, mem, written, records, current⟩ := c
  simp only at hpc hr hc hg
  subst pc
  have hlabel : 1024 ≤ V x := labels_le_valueBound x.t x.n x.b
  have hcursor : 128 + x.t * (x.t + 1) ≤ V x := cursor_le_valueBound x.t x.n x.b
  have hterm : i * x.t ≤ x.t * x.t := Nat.mul_le_mul_right _ hi.le
  have hhead : (x.t : ℤ) + 1 ≤ V x := by
    rw [Nat.mul_add, Nat.mul_one] at hcursor
    omega
  have haddr : 4 + i * x.t + j ≤ V x := by
    rw [Nat.mul_add, Nat.mul_one] at hcursor
    omega
  have hgram : maxEntry x.G ≤ V x := magnitude_le_valueBound x.G x.n
  have hmax := (denseMax_le x i j).trans hgram
  have hval := (cell_magnitude_le x.G i j).trans hgram
  have hin := input_cell x i j hi hj
  set z := Setup.cell x.G i j with hz_def
  have hz : -(V x : ℤ) ≤ z ∧ z ≤ V x := by change z.natAbs ≤ V x at hval; omega
  have habs : (z.natAbs : ℤ) ≤ V x := by exact_mod_cast hval
  have hinput : x.input 0 = x.t := inputArray_height _ _ _ _
  refine Wp.loadInput (a := 4 + i * x.t + j) (fetch (i := 7) rfl) ?_ ?_ (by decide) ?_
  · simp [hr, hc]
  · first_fits [hr, hc, hin, ← hz_def]
  norm [hin]
  have finish (d : Config) (hd : d.pc = 10) (hx : d.mem 6 = z.natAbs)
      (hdg : d.mem 0 = denseMax x i j) (hdr : d.mem 4 = mem 4)
      (hdc : d.mem 5 = j) (hdrow : d.mem 3 = mem 3)
      (hd₁ : d.mem 1 = mem 1) (hd₂ : d.mem 2 = mem 2)
      (hcur : d.current = current) (hrec : d.records = records) :
      Before x d fun k d' =>
        k ≤ 4 ∧ d'.pc = (if j + 1 < x.t then 7 else 14) ∧
        d'.mem 0 = denseMax x i (j + 1) ∧ d'.mem 4 = mem 4 ∧
        d'.mem 5 = (j + 1 : ℕ) ∧ d'.mem 3 = mem 3 ∧
        d'.mem 1 = mem 1 ∧ d'.mem 2 = mem 2 ∧ d'.current = current ∧ d'.records = records := by
    obtain ⟨pc, dm, dw, dr, dc⟩ := d
    simp only at hd hx hdg hdr hdc hdrow hd₁ hd₂ hcur hrec
    subst pc dc dr
    have hx' : dm 6 = entryMagnitude x i j := hx
    by_cases hm : entryMagnitude x i j ≤ denseMax x i j
    · refine Wp.jumpIf_pos (fetch (i := 10) rfl) (by first_cond [hx', hdg])
        (by first_fits [hx, hdg]) ?_
      first_step 12 [hdc]
      by_cases hj' : j + 1 < x.t
      · first_step 13 [hinput]
        apply Wp.done
        simp [hj', denseMax_next, max_eq_left hm, hdg, hdr, hdrow, hd₁, hd₂]
      · first_step 13 [hinput]
        apply Wp.done
        simp [hj', denseMax_next, max_eq_left hm, hdg, hdr, hdrow, hd₁, hd₂]
    · refine Wp.jumpIf_neg (fetch (i := 10) rfl) (by first_cond [hx', hdg])
        (by first_fits [hx, hdg]) ?_
      first_step 11 [hx]
      first_step 12 [hdc]
      by_cases hj' : j + 1 < x.t
      · first_step 13 [hinput]
        apply Wp.done
        simp [hj', denseMax_next, max_eq_right (Nat.le_of_lt (Nat.lt_of_not_ge hm)),
          hdr, hdrow, hd₁, hd₂, hz_def, entryMagnitude]
      · first_step 13 [hinput]
        apply Wp.done
        simp [hj', denseMax_next, max_eq_right (Nat.le_of_lt (Nat.lt_of_not_ge hm)),
          hdr, hdrow, hd₁, hd₂, hz_def, entryMagnitude]
  by_cases hz₀ : 0 ≤ z
  · refine Wp.jumpIf_pos (fetch (i := 8) rfl)
      (by first_cond [← hz_def]) (by first_fits [← hz_def]) ?_
    refine (finish _ rfl ?_ (by simp [hg]) (by simp) (by simp [hc]) (by simp)
      (by simp) (by simp) rfl rfl).mono ?_
    · simp only [Function.update_self]
      omega
    · intro k c hk
      exact ⟨by omega, hk.2⟩
  · refine Wp.jumpIf_neg (fetch (i := 8) rfl)
      (by first_cond [← hz_def]) (by first_fits [← hz_def]) ?_
    first_step 9 [← hz_def]
    refine (finish _ rfl ?_ (by simp [hg]) (by simp) (by simp [hc]) (by simp)
      (by simp) (by simp) rfl rfl).mono ?_
    · simp only [Function.update_self]
      omega
    · intro k c hk
      exact ⟨by omega, hk.2⟩

private theorem scan_entries (x : Instance) (i : ℕ) (hi : i < x.t) (remaining : ℕ) :
    ∀ (j : ℕ), j + remaining + 1 = x.t →
    ∀ (c : Config), c.pc = 7 → c.mem 4 = (4 + i * x.t : ℕ) → c.mem 5 = j →
      c.mem 0 = denseMax x i j →
    Before x c fun k c' =>
      k ≤ 7 * (remaining + 1) ∧ c'.pc = 14 ∧
        c'.mem 0 = denseMax x i x.t ∧ c'.mem 4 = c.mem 4 ∧
        c'.mem 3 = c.mem 3 ∧ c'.mem 1 = c.mem 1 ∧ c'.mem 2 = c.mem 2 ∧
        c'.current = c.current ∧ c'.records = c.records := by
  induction remaining with
  | zero =>
    intro j hj c hpc hr hc hg
    refine (scan_entry x i j hi (by omega) c hpc hr hc hg).mono ?_
    rintro k c' ⟨hk, hp, hg', hr', _, hi', hd', ho', hcur, hrec⟩
    have he : j + 1 = x.t := by omega
    rw [he] at hp hg'
    exact ⟨by omega, by simpa using hp, hg', hr', hi', hd', ho', hcur, hrec⟩
  | succ k ih =>
    intro j hj c hpc hr hc hg
    refine (scan_entry x i j hi (by omega) c hpc hr hc hg).bind ?_
    rintro k₁ c₁ ⟨hk₁, hp, hg', hr', hc', hi', hd', ho', hcur, hrec⟩
    have hl : j + 1 < x.t := by omega
    simp only [hl, ↓reduceIte] at hp
    refine (ih (j+1) (by omega) c₁ hp (hr'.trans hr) hc' hg').mono ?_
    rintro k₂ c₂ ⟨hk₂, hp₂, hg₂, hr₂, hi₂, hd₂, ho₂, hcur₂, hrec₂⟩
    exact ⟨by omega, hp₂, hg₂, hr₂.trans hr', hi₂.trans hi', hd₂.trans hd',
      ho₂.trans ho', hcur₂.trans hcur, hrec₂.trans hrec⟩

private theorem scan_row (x : Instance) (i : ℕ) (hi : i < x.t) (c : Config)
    (hpc : c.pc = 6) (hi₀ : c.mem 3 = i) (hr : c.mem 4 = (4 + i * x.t : ℕ))
    (hg : c.mem 0 = denseMax x i 0) :
    Before x c fun k c' =>
      k ≤ 7 * x.t + 4 ∧ c'.pc = (if i + 1 < x.t then 6 else 17) ∧
        c'.mem 0 = denseMax x (i + 1) 0 ∧ c'.mem 3 = (i + 1 : ℕ) ∧
        c'.mem 4 = (4 + (i + 1) * x.t : ℕ) ∧ c'.mem 1 = c.mem 1 ∧
        c'.mem 2 = c.mem 2 ∧ c'.current = c.current ∧ c'.records = c.records := by
  obtain ⟨pc, mem, written, records, current⟩ := c
  simp only at hpc hi₀ hr hg
  subst pc
  have hlabel : 1024 ≤ V x := labels_le_valueBound x.t x.n x.b
  have hcursor : 128 + x.t * (x.t + 1) ≤ V x := cursor_le_valueBound x.t x.n x.b
  have hterm : (i + 1) * x.t ≤ x.t * x.t := Nat.mul_le_mul_right _ (by omega)
  have hterm' : i * x.t ≤ x.t * x.t := Nat.mul_le_mul_right _ hi.le
  have ht : 0 < x.t := by omega
  have hhead : (x.t : ℤ) + 1 ≤ V x := by
    rw [Nat.mul_add, Nat.mul_one] at hcursor
    omega
  have he : (4 + i * x.t : ℕ) + x.t = 4 + (i + 1) * x.t := by ring
  have haddr : 4 + (i + 1) * x.t ≤ V x := by
    rw [Nat.mul_add, Nat.mul_one] at hcursor
    omega
  have hinput : x.input 0 = x.t := inputArray_height _ _ _ _
  first_step 6
  refine (scan_entries x i hi (x.t - 1) 0 (by omega) _ rfl (by simp [hr])
    (by simp) (by simp [hg])).bind ?_
  rintro k ⟨pc, m, w, r, cur⟩ ⟨hk, hp, hg', hr', hi', hd, ho, hcur, hrec⟩
  simp only at hp hg' hr' hi' hd ho hcur hrec
  subst pc cur r
  have hr₁ : m 4 = (4 + i * x.t : ℕ) := hr'.trans (by simpa using hr)
  have hi₁ : m 3 = i := hi'.trans (by simpa using hi₀)
  have hd₁ : m 1 = mem 1 := hd.trans (by simp)
  have ho₁ : m 2 = mem 2 := ho.trans (by simp)
  first_step 14 [hr₁, hinput]
  first_step 15 [hi₁]
  by_cases hnext : i + 1 < x.t
  · first_step 16 [hinput]
    apply Wp.done
    simp [hnext, hg', denseMax_row, hd₁, ho₁]
    constructor <;> first | omega | ring
  · first_step 16 [hinput]
    apply Wp.done
    simp [hnext, hg', denseMax_row, hd₁, ho₁]
    constructor <;> first | omega | ring

private theorem scan_rows (x : Instance) (remaining : ℕ) :
    ∀ (i : ℕ), i + remaining + 1 = x.t →
    ∀ (c : Config), c.pc = 6 → c.mem 3 = i → c.mem 4 = (4 + i * x.t : ℕ) →
      c.mem 0 = denseMax x i 0 →
    Before x c fun k c' =>
      k ≤ (remaining + 1) * (7 * x.t + 4) ∧ c'.pc = 17 ∧
        c'.mem 0 = maxEntry x.G ∧ c'.mem 1 = c.mem 1 ∧ c'.mem 2 = c.mem 2 ∧
        c'.current = c.current ∧ c'.records = c.records := by
  induction remaining with
  | zero =>
    intro i hi c hpc hc hr hg
    refine (scan_row x i (by omega) c hpc hc hr hg).mono ?_
    rintro k c' ⟨hk, hp, hg', _, _, hd, ho, hcur, hrec⟩
    have he : i + 1 = x.t := by omega
    rw [he, denseMax_eq] at hg'
    simp only [he, lt_self_iff_false, ↓reduceIte] at hp
    exact ⟨by simpa using hk, hp, hg', hd, ho, hcur, hrec⟩
  | succ k ih =>
    intro i hi c hpc hc hr hg
    refine (scan_row x i (by omega) c hpc hc hr hg).bind ?_
    rintro k₁ c₁ ⟨hk₁, hp, hg', hc', hr', hd, ho, hcur, hrec⟩
    have hlt : i + 1 < x.t := by omega
    simp only [hlt, ↓reduceIte] at hp
    refine (ih (i + 1) (by omega) c₁ hp hc' hr' hg').mono ?_
    rintro k₂ c₂ ⟨hk₂, hp₂, hg₂, hd₂, ho₂, hcur₂, hrec₂⟩
    refine ⟨?_, hp₂, hg₂, hd₂.trans hd, ho₂.trans ho, hcur₂.trans hcur, hrec₂.trans hrec⟩
    rw [Nat.succ_mul (k + 1)]
    omega

private def diagonalFlag (x : Instance) (i : ℕ) : ℤ :=
  if ∀ j < i, 0 ≤ Setup.cell x.G j j then 1 else 0

private theorem diagonalFlag_succ (x : Instance) (i : ℕ) :
    diagonalFlag x (i + 1) = if 0 ≤ Setup.cell x.G i i then diagonalFlag x i else 0 := by
  unfold diagonalFlag
  by_cases h : 0 ≤ Setup.cell x.G i i <;>
    simp only [Nat.forall_lt_succ_right, h, and_true, and_false, ↓reduceIte]

private theorem diagonalFlag_eq (x : Instance) :
    diagonalFlag x x.t = if nonnegative x.G then 1 else 0 := by
  unfold diagonalFlag
  have h : (∀ j < x.t, 0 ≤ Setup.cell x.G j j) ↔ ∀ i, 0 ≤ x.G i i :=
    ⟨fun h i => by simpa only [Setup.cell_val] using h i.val i.isLt,
      fun h j hj => (Setup.cell_val x.G ⟨j, hj⟩ ⟨j, hj⟩).symm ▸ h (⟨j, hj⟩ : Fin x.t)⟩
  simp [h, nonnegative_iff]

private theorem scan_diagonal_entry (x : Instance) (i : ℕ) (hi : i < x.t)
    (c : Config) (hpc : c.pc = 20) (hi₀ : c.mem 3 = i)
    (haddr : c.mem 7 = (4 + i * (x.t + 1) : ℕ)) (hs : c.mem 8 = (x.t + 1 : ℕ))
    (hd : c.mem 1 = diagonalMax x.G i) (ho : c.mem 2 = diagonalFlag x i) :
    Before x c fun k c' =>
      k ≤ 8 ∧ c'.pc = (if i + 1 < x.t then 20 else 28) ∧
        c'.mem 3 = (i + 1 : ℕ) ∧ c'.mem 7 = (4 + (i + 1) * (x.t + 1) : ℕ) ∧
        c'.mem 8 = (x.t + 1 : ℕ) ∧ c'.mem 1 = diagonalMax x.G (i + 1) ∧
        c'.mem 2 = diagonalFlag x (i + 1) ∧ c'.mem 0 = c.mem 0 ∧
        c'.current = c.current ∧ c'.records = c.records := by
  obtain ⟨pc, mem, written, records, current⟩ := c
  simp only at hpc hi₀ haddr hs hd ho
  subst pc
  have hlabel : 1024 ≤ V x := labels_le_valueBound x.t x.n x.b
  have hcursor : 128 + x.t * (x.t + 1) ≤ V x := cursor_le_valueBound x.t x.n x.b
  have hmul : (i + 1) * (x.t + 1) ≤ x.t * (x.t + 1) := Nat.mul_le_mul_right _ (by omega)
  have hmul' : i * (x.t + 1) ≤ x.t * (x.t + 1) := Nat.mul_le_mul_right _ hi.le
  have hhead : x.t + 1 ≤ V x := by rw [Nat.mul_add, Nat.mul_one] at hcursor; omega
  have he : (4 + i * (x.t + 1) : ℕ) + (x.t + 1) = 4 + (i + 1) * (x.t + 1) := by ring
  have hin : x.input (4 + i * (x.t + 1)) = Setup.cell x.G i i := by
    rw [show 4 + i * (x.t + 1) = 4 + i * x.t + i by ring]
    exact input_cell x i i hi hi
  have hinput : x.input 0 = x.t := inputArray_height _ _ _ _
  set z := Setup.cell x.G i i with hz_def
  have hz : -(V x : ℤ) ≤ z ∧ z ≤ V x := by
    have : z.natAbs ≤ V x := (cell_magnitude_le x.G i i).trans (magnitude_le_valueBound x.G x.n)
    omega
  have hmax : diagonalMax x.G i ≤ V x :=
    (diagonalMax_le x.G i).trans (magnitude_le_valueBound x.G x.n)
  have hnext : (diagonalMax x.G (i + 1) : ℤ) = max (diagonalMax x.G i : ℤ) z :=
    cast_max_diagonal _ _
  have finish (d : Config) (hp : d.pc = 23) (hv : d.mem 6 = z)
      (hm : d.mem 1 = diagonalMax x.G i) (hf : d.mem 2 = diagonalFlag x (i + 1))
      (ha : d.mem 7 = (4 + i * (x.t + 1) : ℕ)) (hs' : d.mem 8 = (x.t + 1 : ℕ))
      (hi' : d.mem 3 = i) (hg : d.mem 0 = mem 0)
      (hcur : d.current = current) (hrec : d.records = records) :
      Before x d fun k d' =>
        k ≤ 5 ∧ d'.pc = (if i + 1 < x.t then 20 else 28) ∧
          d'.mem 3 = (i + 1 : ℕ) ∧ d'.mem 7 = (4 + (i + 1) * (x.t + 1) : ℕ) ∧
          d'.mem 8 = (x.t + 1 : ℕ) ∧ d'.mem 1 = diagonalMax x.G (i + 1) ∧
          d'.mem 2 = diagonalFlag x (i + 1) ∧ d'.mem 0 = mem 0 ∧
          d'.current = current ∧ d'.records = records := by
    obtain ⟨pc, dm, dw, dr, dc⟩ := d
    simp only at hp hv hm hf ha hs' hi' hg hcur hrec
    subst pc dr dc
    by_cases hle : z ≤ (diagonalMax x.G i : ℤ)
    · refine Wp.jumpIf_pos (fetch (i := 23) rfl)
        (by first_cond [hv, hm]) (by first_fits [hv, hm]) ?_
      first_step 25 [ha, hs']
      first_step 26 [hi']
      by_cases hlt : i + 1 < x.t
      · first_step 27 [hinput]
        apply Wp.done
        simp [hlt, hs', hm, hnext, max_eq_left hle, hf, hg]; ring
      · first_step 27 [hinput]
        apply Wp.done
        simp [hlt, hs', hm, hnext, max_eq_left hle, hf, hg]; ring
    · refine Wp.jumpIf_neg (fetch (i := 23) rfl)
        (by first_cond [hv, hm]) (by first_fits [hv, hm]) ?_
      first_step 24 [hv]
      first_step 25 [ha, hs']
      first_step 26 [hi']
      by_cases hlt : i + 1 < x.t
      · first_step 27 [hinput]
        apply Wp.done
        simp [hlt, hs', hnext, max_eq_right (le_of_not_ge hle), hf, hg]; ring
      · first_step 27 [hinput]
        apply Wp.done
        simp [hlt, hs', hnext, max_eq_right (le_of_not_ge hle), hf, hg]; ring
  refine Wp.loadInput (a := 4 + i * (x.t + 1)) (fetch (i := 20) rfl) ?_ ?_ (by decide) ?_
  · simp [haddr]
  · first_fits [haddr, hin, ← hz_def]
  norm [hin, ← hz_def]
  by_cases hz₀ : 0 ≤ z
  · refine Wp.jumpIf_pos (fetch (i := 21) rfl) (by first_cond) (by first_fits) ?_
    refine (finish _ rfl (by simp) (by simp [hd]) ?_ (by simp [haddr]) (by simp [hs])
      (by simp [hi₀]) (by simp) rfl rfl).mono ?_
    · simp [ho, diagonalFlag_succ, ← hz_def, hz₀]
    · intro k c' hk
      exact ⟨by omega, hk.2⟩
  · refine Wp.jumpIf_neg (fetch (i := 21) rfl) (by first_cond) (by first_fits) ?_
    first_step 22
    refine (finish _ rfl (by simp) (by simp [hd]) ?_ (by simp [haddr]) (by simp [hs])
      (by simp [hi₀]) (by simp) rfl rfl).mono ?_
    · simp [diagonalFlag_succ, ← hz_def, hz₀]
    · intro k c' hk
      exact ⟨by omega, hk.2⟩

private theorem scan_diagonal (x : Instance) (remaining : ℕ) :
    ∀ (i : ℕ), i + remaining + 1 = x.t →
    ∀ (c : Config), c.pc = 20 → c.mem 3 = i → c.mem 7 = (4 + i * (x.t + 1) : ℕ) →
      c.mem 8 = (x.t + 1 : ℕ) → c.mem 1 = diagonalMax x.G i →
      c.mem 2 = diagonalFlag x i →
    Before x c fun k c' =>
      k ≤ 8 * (remaining + 1) ∧ c'.pc = 28 ∧ c'.mem 0 = c.mem 0 ∧
        c'.mem 1 = maxDiag x.G ∧ c'.mem 2 = (if nonnegative x.G then 1 else 0) ∧
        c'.current = c.current ∧ c'.records = c.records := by
  induction remaining with
  | zero =>
    intro i hi c hpc hindex haddr hs hd ho
    refine (scan_diagonal_entry x i (by omega) c hpc hindex haddr hs hd ho).mono ?_
    rintro k c' ⟨hk, hp, _, _, _, hd', ho', hg', hcur, hrec⟩
    have he : i + 1 = x.t := by omega
    rw [he, diagonalMax_eq] at hd'
    rw [he, diagonalFlag_eq] at ho'
    simp only [he, lt_self_iff_false, ↓reduceIte] at hp
    exact ⟨by omega, hp, hg', hd', ho', hcur, hrec⟩
  | succ k ih =>
    intro i hi c hpc hindex haddr hs hd ho
    refine (scan_diagonal_entry x i (by omega) c hpc hindex haddr hs hd ho).bind ?_
    rintro k₁ c₁ ⟨hk₁, hp, hi', ha', hs', hd', ho', hg', hcur, hrec⟩
    have hlt : i + 1 < x.t := by omega
    simp only [hlt, ↓reduceIte] at hp
    refine (ih (i + 1) (by omega) c₁ hp hi' ha' hs' hd' ho').mono ?_
    rintro k₂ c₂ ⟨hk₂, hp₂, hg₂, hd₂, ho₂, hcur₂, hrec₂⟩
    exact ⟨by omega, hp₂, hg₂.trans hg', hd₂, ho₂, hcur₂.trans hcur, hrec₂.trans hrec⟩

private theorem scan_input (x : Instance) :
    Before x Config.init fun k c =>
      k ≤ 7 * x.t * x.t + 12 * x.t + 9 ∧ c.pc = 28 ∧
        c.mem 0 = x.setup.maxEntry ∧ c.mem 1 = x.setup.maxDiag ∧
        c.mem 2 = (if x.setup.nonneg then 1 else 0) ∧ c.current = [] ∧ c.records = [] := by
  simp only [Setup.prepare_maxEntry, Setup.prepare_maxDiag, Setup.prepare_nonneg]
  have hlabel : 1024 ≤ V x := labels_le_valueBound x.t x.n x.b
  have hcursor : 128 + x.t * (x.t + 1) ≤ V x := cursor_le_valueBound x.t x.n x.b
  have hhead : x.t + 1 ≤ V x := by rw [Nat.mul_add, Nat.mul_one] at hcursor; omega
  have hinput : x.input 0 = x.t := inputArray_height _ _ _ _
  first_step 0
  first_step 1
  first_step 2
  by_cases ht : x.t = 0
  · first_step 3 [hinput]
    have hg : maxEntry x.G = 0 := by rw [← denseMax_eq, ht]; rfl
    have hd : maxDiag x.G = 0 := (diagonalMax_eq x.G).symm.trans (congrArg (diagonalMax x.G) ht)
    have hn : (if nonnegative x.G then (1 : ℤ) else 0) = 1 := by
      rw [← diagonalFlag_eq, ht]
      simp [diagonalFlag]
    apply Wp.done
    simp [hg, hd, hn, ht]
  · first_step 3 [hinput]
    first_step 4
    first_step 5
    refine (scan_rows x (x.t - 1) 0 (by omega) _ rfl (by simp) (by simp)
      (by rfl)).bind ?_
    rintro k ⟨pc, m, w, r, cur⟩ ⟨hk, hp, hg, hd, ho, hcur, hrec⟩
    simp only at hp hg hd ho hcur hrec
    subst pc
    have hd₀ : m 1 = 0 := hd
    have ho₁ : m 2 = 1 := ho
    first_step 17
    first_step 18
    first_step 19 [hinput]
    refine (scan_diagonal x (x.t - 1) 0 (by omega) _ rfl (by simp) (by simp)
      (by simp [Nat.cast_add]) (by simp [hd₀, prefixMax]) (by simp [ho₁, diagonalFlag])).mono ?_
    rintro k' c' ⟨hk', hp', hg', hd', ho', hcur', hrec'⟩
    have ht' : x.t - 1 + 1 = x.t := by omega
    rw [ht'] at hk hk'
    refine ⟨?_, hp', ?_, hd', ho', hcur'.trans hcur, hrec'.trans hrec⟩
    · have hs : x.t * (7 * x.t + 4) = 7 * x.t * x.t + 4 * x.t := by ring
      omega
    · simpa using hg'.trans hg

/-- The ordinary reads that store the clipped bound after the bound comparison. -/
private theorem read_bound (x : Instance) (c : Config)
    (hd : c.mem 1 = maxDiag x.G)
    (hp : c.pc = if x.input 3 < c.mem 1 then 31 else 29) :
    After x c fun k c' =>
      k ≤ 3 ∧ c'.pc = 35 ∧ c'.mem 9 = clip x.B x.G ∧
        c'.mem 2 = c.mem 2 ∧ c'.current = c.current ∧ c'.records = c.records := by
  obtain ⟨pc, m, w, r, cur⟩ := c
  simp only at hp hd
  have hlabel : 1024 ≤ V x := labels_le_valueBound x.t x.n x.b
  have hdiag : maxDiag x.G ≤ V x :=
    (maxDiag_le_maxEntry x.G).trans (magnitude_le_valueBound x.G x.n)
  rcases hB : x.B with _ | b
  · have hb : x.input 3 = -1 := by simp [hB]
    have hp' : pc = 31 := by simp only [hp, hb, hd]; split <;> omega
    subst pc
    first_step 31 [hb]
    first_step 34 [hd]
    apply Wp.done
    simp [clip]
  · have hb : x.input 3 = b := by simp [hB]
    by_cases hlt : b < maxDiag x.G
    · have hp' : pc = 31 := by simp only [hp, hb, hd]; split <;> omega
      subst pc
      have hb' : b ≤ V x := by omega
      first_step 31 [hb]
      first_step 32 [hb]
      first_step 33
      apply Wp.done
      simp [clip, min_eq_right hlt.le]
    · have hp' : pc = 29 := by simp only [hp, hb, hd]; split <;> omega
      subst pc
      first_step 29 [hd]
      first_step 30
      apply Wp.done
      simp [clip, min_eq_left (le_of_not_gt hlt)]

private theorem finish_setup (x : Instance) (c : Config) (hp : c.pc = 35)
    (hb : c.mem 9 = clip x.B x.G) (ho : c.mem 2 = if nonnegative x.G then 1 else 0) :
    After x c fun k c' =>
      k ≤ 5 ∧ c'.pc = (if nonnegative x.G then eliminationAt else FirstSetup.halt firstSetupAt) ∧
        c'.mem 9 = x.setup.radius ∧ c'.current = c.current ∧ c'.records = c.records := by
  simp only [Setup.prepare_radius]
  obtain ⟨pc, m, w, r, cur⟩ := c
  simp only at hp hb ho
  subst pc
  have hlabel : 1024 ≤ V x := labels_le_valueBound x.t x.n x.b
  have hdiag : maxDiag x.G ≤ V x :=
    (maxDiag_le_maxEntry x.G).trans (magnitude_le_valueBound x.G x.n)
  have hclip : clip x.B x.G ≤ V x := by
    cases x.B <;> simp [clip, hdiag, min_le_iff]
  have hinput : x.input 2 = x.D.position := inputArray_alphabet _ _ _ _
  have last (d : Config) (hd : d.pc = 38) (he : d.mem 9 = x.E)
      (hf : d.mem 2 = if nonnegative x.G then 1 else 0)
      (hr : d.records = r) (hc : d.current = cur) :
      After x d fun k d' =>
        k ≤ 2 ∧ d'.pc = (if nonnegative x.G then eliminationAt else FirstSetup.halt firstSetupAt) ∧
          d'.mem 9 = x.E ∧ d'.current = cur ∧ d'.records = r := by
    obtain ⟨pc, dm, dw, dr, dc⟩ := d
    simp only at hd he hf hr hc
    subst pc dr dc
    cases hn : nonnegative x.G with
    | false =>
      refine Wp.jumpIf_pos (fetch (i := 38) rfl) ?_ ?_ ?_
      · simp [Comparison.holds, Operand.val, Reg.nonnegative, hf, hn]
      · first_fits [hf, hn, Reg.nonnegative]
      exact Wp.done ⟨by decide, rfl, he, rfl, rfl⟩
    | true =>
      refine Wp.jumpIf_neg (fetch (i := 38) rfl) ?_ ?_ ?_
      · simp [Comparison.holds, Operand.val, Reg.nonnegative, hf, hn]
      · first_fits [hf, hn, Reg.nonnegative]
      refine Wp.jump (fetch (i := 39) rfl) ?_ ?_
      · change (41 : ℤ) ≤ V x
        omega
      exact Wp.done ⟨by decide, rfl, he, rfl, rfl⟩
  cases hD : x.D with
  | integers =>
    first_step 35 [hinput, hD, Alphabet.position]
    refine (last _ rfl (by simpa [Instance.E, clippedBound, hD] using hb) ho rfl rfl).mono ?_
    intro k c' hk
    exact ⟨by omega, by simpa only [Instance.E, hD] using hk.2⟩
  | sign | ternary =>
    first_step 35 [hinput, hD, Alphabet.position]
    by_cases hb₁ : clip x.B x.G ≤ 1
    · first_step 36 [hb]
      refine (last _ rfl (by simpa [Instance.E, clippedBound, hD, min_eq_right hb₁] using hb)
        ho rfl rfl).mono ?_
      intro k c' hk
      exact ⟨by omega, by simpa only [Instance.E, hD] using hk.2⟩
    · first_step 36 [hb]
      first_step 37
      refine (last _ rfl ?_ (by simp [ho]) rfl rfl).mono ?_
      · simp [Instance.E, clippedBound, hD, min_eq_left (le_of_not_ge hb₁)]
      · intro k c' hk
        exact ⟨by omega, by simpa only [Instance.E, hD] using hk.2⟩

private theorem initial_space (x : Instance) :
    space x.input x.size Config.init ≤ (x.t * x.t + 4) * (x.W + 1) + boundBits x.B := by
  have hV : bits (V x : ℕ) ≤ x.W := valueBound_bits x.t x.n x.b
  have hlabel : 1024 ≤ V x := labels_le_valueBound x.t x.n x.b
  have hcursor : 128 + x.t * (x.t + 1) ≤ V x := cursor_le_valueBound x.t x.n x.b
  have ht : x.t ≤ V x := by rw [Nat.mul_add, Nat.mul_one] at hcursor; omega
  have hn : x.n ≤ V x := dimension_le_valueBound x.t x.n x.b
  have hg : maxEntry x.G ≤ V x := magnitude_le_valueBound x.G x.n
  have hcell (a : ℕ) (ha : a ∈ Finset.range x.size) :
      cellBits (x.input a) ≤ x.W + 1 + (if a = 3 then boundBits x.B else 0) := by
    by_cases h3 : a = 3
    · subst a
      simp only [inputArray_bound, ↓reduceIte, cellBits]
      cases hB : x.B with
      | none =>
        simp only [Option.elim, boundBits, Nat.add_zero]
        exact Nat.add_le_add_right ((bits_le_of_mem (V := V x) (z := -1) (by omega)).trans hV) _
      | some b =>
        simp only [Option.elim]
        have h := bits_bound b
        omega
    · simp only [h3, ↓reduceIte, Nat.add_zero, cellBits]
      apply Nat.add_le_add_right
      refine (bits_le_of_mem (V := V x) ?_).trans hV
      by_cases h0 : a = 0
      · subst a
        change -(V x : ℤ) ≤ (x.t : ℤ) ∧ (x.t : ℤ) ≤ V x
        omega
      by_cases h1 : a = 1
      · subst a
        change -(V x : ℤ) ≤ (x.n : ℤ) ∧ (x.n : ℤ) ≤ V x
        omega
      by_cases h2 : a = 2
      · subst a
        change -(V x : ℤ) ≤ x.D.position ∧ x.D.position ≤ V x
        cases x.D <;> simp only [Alphabet.position] <;> omega
      have ha' : a < x.t * x.t + 4 := Finset.mem_range.mp ha
      have hlt : a - 4 < x.t * x.t := by omega
      let ij := finProdFinEquiv.symm (⟨a - 4, hlt⟩ : Fin (x.t * x.t))
      have hh : x.input a = x.G ij.1 ij.2 := by
        change inputArray x.n x.D x.B x.G a = _
        simp only [inputArray, h0, h1, h2, h3, ↓reduceIte, dite_eq_left hlt, ij]
      rw [hh]
      have hentry := (entry_le x.G ij.1 ij.2).trans hg
      omega
  have hs := Finset.sum_le_sum (s := Finset.range x.size) hcell
  simp only [space, Config.init, Finset.sum_empty, Nat.add_zero]
  refine hs.trans_eq ?_
  rw [Finset.sum_add_distrib]
  simp [Finset.mem_range, inputSize, Nat.add_comm]

/-- The first setup reaches the clipping instruction, pays the one possibly wide comparison,
and reaches elimination or halt without writing any output. -/
theorem _root_.HadamardCount.Listing.Machine.firstSetup_contract : FirstSetupContract := by
  intro x
  obtain ⟨k, c, hr, hk, hpc, hg, hd, ho, hcur, hrec⟩ := scan_input x
  rw [Setup.prepare_maxDiag] at hd
  rw [Setup.prepare_nonneg] at ho
  have hV : bits (V x : ℕ) ≤ x.W := valueBound_bits x.t x.n x.b
  have hlabel : 1024 ≤ V x := labels_le_valueBound x.t x.n x.b
  have hdiag : maxDiag x.G ≤ V x :=
    (maxDiag_le_maxEntry x.G).trans (magnitude_le_valueBound x.G x.n)
  let unit := (bits (V x : ℕ) + 1) ^ 2
  have hunit : unit ≤ (x.W + 1) ^ 2 := Nat.pow_le_pow_left (Nat.succ_le_succ hV) _
  have hbudget : space x.input x.size Config.init +
      (9 + 1) * (bits (V x : ℕ) + 1) ≤ x.setup.space := by
    rw [prepare_space]
    change _ ≤ (20 + x.t * x.t + 2 * x.t + x.n) * (x.W + 1) + boundBits x.B
    have hs := initial_space x
    have he : (x.t * x.t + 4) * (x.W + 1) + 10 * (x.W + 1) =
        (x.t * x.t + 14) * (x.W + 1) := by ring
    have hle := Nat.mul_le_mul_right (x.W + 1)
      (show x.t * x.t + 14 ≤ 20 + x.t * x.t + 2 * x.t + x.n by omega)
    omega
  have hprefix : space x.input x.size Config.init +
      prefixCells.card * (bits (V x : ℕ) + 1) ≤ x.setup.space := by
    have hc : prefixCells.card = 9 := by decide
    rw [hc]
    omega
  have hc := (hr.agrees k le_rfl).space_le (I := x.input) x.size
  rw [hr.iterate] at hc
  have hspace : space x.input x.size c ≤ x.setup.space := by
    exact hc.trans hprefix
  have hf : listingProgram[c.pc]? =
      some (.jumpIf .lt (inp 3) (reg 1) 31) := hpc ▸ fetch (i := 28) rfl
  let d := { c with pc := if x.input 3 < c.mem 1 then 31 else 29 }
  have hs : step listingProgram x.input c = some d := by
    unfold step
    rw [hf]
    by_cases h : x.input 3 < c.mem 1 <;>
      simp only [Instruction.exec, Comparison.holds, Operand.val_input, Operand.val_memory,
        d, hpc, inp, reg, h, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte]
  have hwide : cost listingProgram x.input c ≤ unit + boundTerm x.B := by
    cases hB : x.B with
    | none =>
      have hb : x.input 3 = -1 := by simp [hB]
      have hfit : Fits (V x) x.input c.mem (.jumpIf .lt (inp 3) (reg 1) 31) := by
        change InRange _ [3, x.input 3, 1, c.mem 1, 31]
        simp only [inRange_cons, inRange_nil, hb, hd, and_true]
        omega
      exact cost_le hf hfit
    | some b =>
      have hb : x.input 3 = b := by simp [hB]
      have hm : V x ≤ max (V x) b := le_max_left _ _
      have hb' : b ≤ max (V x) b := le_max_right _ _
      have hfit : Fits (max (V x) b) x.input c.mem (.jumpIf .lt (inp 3) (reg 1) 31) := by
        change InRange _ [3, x.input 3, 1, c.mem 1, 31]
        simp only [inRange_cons, inRange_nil, hb, hd, and_true]
        omega
      have hbits := Nat.pow_le_pow_left (Nat.succ_le_succ (bits_bound b)) 2
      have hh := cost_le_wide hf hfit
      exact hh.trans (Nat.add_le_add_left hbits unit)
  have hwide_run :
      Within listingProgram x.input x.size c 1 (unit + boundTerm x.B) x.setup.space d :=
    Within.single hs hwide hspace hspace
  have tail : After x d fun j c' =>
      j ≤ 8 ∧ c'.pc = (if nonnegative x.G then eliminationAt else FirstSetup.halt firstSetupAt) ∧
        c'.mem 9 = x.E ∧ c'.current = [] ∧ c'.records = [] := by
    refine (read_bound x d hd rfl).bind ?_
    rintro j e ⟨hj, hp, hb, hflag, hcur', hrec'⟩
    refine (finish_setup x e hp hb (hflag.trans ho)).mono ?_
    rintro j' c' ⟨hj', hp', hb', hcur'', hrec''⟩
    rw [Setup.prepare_radius] at hb'
    exact ⟨by omega, hp', hb', hcur''.trans (hcur'.trans hcur), hrec''.trans (hrec'.trans hrec)⟩
  obtain ⟨j, c', hr', hj, hp', hb', hcur', hrec'⟩ := tail
  have htail_space : space x.input x.size d + boundCells.card * (bits (V x : ℕ) + 1) ≤
      x.setup.space := by
    have hp : prefixCells.card = 9 := by decide
    have ht : boundCells.card = 1 := by decide
    rw [hp] at hc
    change space x.input x.size c + boundCells.card * (bits (V x : ℕ) + 1) ≤ _
    rw [ht]
    omega
  have hrun := ((hr.within hprefix).trans hwide_run).trans (hr'.within htail_space)
  refine ⟨_, ?_, _, c', hrun, hp', ?_, hcur', hrec'⟩
  · rw [prepare_spent]
    have hk' : k + 1 + j + 1 ≤ 10 * x.t * x.t + 14 * x.t + 4 * x.n + 20 := by
      nlinarith
    have hbase := Nat.mul_le_mul hk' hunit
    have hsmall : (k + 1 + j) * unit + unit = (k + 1 + j + 1) * unit := by ring
    have hsum : k * unit + (unit + boundTerm x.B) + j * unit =
        (k + 1 + j) * unit + boundTerm x.B := by ring
    have hpos : 1 ≤ unit := Nat.one_le_pow _ _ (Nat.succ_pos _)
    change k * unit + (unit + boundTerm x.B) + j * unit + 3 * boundTerm x.B + _ ≤ _
    change _ ≤ (10 * x.t * x.t + 14 * x.t + 4 * x.n + 20) * (x.W + 1) ^ 2 + 4 * boundTerm x.B
    rw [hsum]
    split <;> omega
  · have hg' := hr'.mem_eq_of_notMem (a := 0) (by decide)
    have hd' := hr'.mem_eq_of_notMem (a := 1) (by decide)
    have ho' := hr'.mem_eq_of_notMem (a := 2) (by decide)
    exact ⟨hg'.trans hg, hd'.trans hd, ho'.trans ho, hb'⟩

end FirstSetupProof

end HadamardCount.Listing.Machine
