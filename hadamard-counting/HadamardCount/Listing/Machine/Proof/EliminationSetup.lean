/-
Copyright (c) 2026 Benedek Blackthorn. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HadamardCount.Listing.Machine.Contracts
import HadamardCount.Listing.Machine.Input
import HadamardCount.Listing.Machine.Tactic

/-!
# Elimination setup and resource bounds

The setup computes the Gram width, coefficient bounds and array addresses.
The same time and space bounds apply to the later elimination blocks.
-/

public section

namespace HadamardCount.Listing.Machine

open Code Code.Reg
open Listing.Elimination (coeffBits quota arenaWords certifiedPlanAtBits runWithFuel FuelM)


/-- A width for the integers used during elimination, including products and addresses. -/
@[expose]
def eliminationWidth (x : Instance) : ℕ := 4 * x.bc + 32

/-- The corresponding bound in absolute value. -/
@[expose]
def eliminationLimit (x : Instance) : ℕ := 2 ^ eliminationWidth x - 1

/-- Extend a suffix decomposition on the right under left-associated list append. -/
theorem suffix_snoc {α : Type*} {a b c : List α}
    (h : ∃ pre : List α, a = pre ++ b) : ∃ pre : List α, a ++ c = pre ++ (b ++ c) := by
  rcases h with ⟨pre, rfl⟩
  exact ⟨pre, List.append_assoc pre b c⟩

/-- The length of the placed elimination block. -/
theorem eliminationBlock_length : eliminationBlock.length = 220 :=
  elimination_code_length _ _ _

private theorem eliminationBlock_exits :
    ∃ pre : Program, pre.length = 218 ∧
      eliminationBlock = pre ++ [.jump pivotCopyAt, .jump fullSetupAt] := by
  have h : ∃ pre : Program,
      eliminationBlock = pre ++ [.jump pivotCopyAt, .jump fullSetupAt] := by
    unfold eliminationBlock Code.Elimination.code
    exact ⟨_, rfl⟩
  rcases h with ⟨pre, heq⟩
  refine ⟨pre, ?_, heq⟩
  have hlen := eliminationBlock_length
  rw [heq, List.length_append] at hlen
  change pre.length + 2 = 220 at hlen
  omega

/-- The rejection jump of the elimination block targets the full search setup. -/
theorem eliminationBlock_rejected : eliminationBlock[219]? = some (.jump fullSetupAt) := by
  obtain ⟨pre, hlen, heq⟩ := eliminationBlock_exits
  rw [heq, List.getElem?_append_right (by omega), hlen]
  rfl

private theorem coeffBits_le (x : Instance) : x.bc ≤ 4 * parameterSum x ^ 2 + 4 := by
  unfold Instance.bc coeffBits
  have h : (x.t + x.n + 2) * (x.b + x.t + 2) ≤ parameterSum x ^ 2 := by
    rw [pow_two]
    apply Nat.mul_le_mul <;> dsimp [parameterSum] <;> omega
  rw [Nat.mul_assoc]
  omega

private theorem eliminationWidth_le (x : Instance) :
    eliminationWidth x ≤ Listing.Elimination.wordBits x.t x.n x.b := by
  unfold eliminationWidth Listing.Elimination.wordBits Instance.bc
  omega

private theorem eliminationLimit_bits (x : Instance) :
    bits (eliminationLimit x : ℕ) ≤ eliminationWidth x := by
  change (eliminationLimit x).size ≤ eliminationWidth x
  exact Nat.size_le.mpr (Nat.sub_lt (Nat.two_pow_pos _) (by decide))

/-- Composing two fuelled operations cannot restore fuel spent by the first. -/
theorem remainingFuel_bind_le {α β : Type} (p : FuelM α) (f : α → FuelM β) (g : ℕ) :
    ((p >>= f).run g).2.val ≤ (p.run g).2.val := by
  change ((FuelM.bind p f).run g).2.val ≤ _
  cases hv : (p.run g).1 with
  | none => simp [FuelM.bind, hv]
  | some a =>
    simpa [FuelM.bind, hv] using Nat.le_of_lt_succ ((f a).run (p.run g).2.val).2.isLt

private theorem fuel_le_after_grid {m : ℕ} (n w g : ℕ) (G : ZMat m m) (hg : 3 ≤ g) :
    ((Listing.Elimination.proposeAndCertify w n G).run g).2.val ≤ g - 3 := by
  have hgrid : ((Listing.Elimination.grid (m := m) m m
      (Listing.Elimination.inputWord (b := w) G)).run g).2.val ≤ g - 3 := by
    unfold Listing.Elimination.grid
    apply (remainingFuel_bind_le _ _ g).trans
    simp only [Listing.Elimination.instr, ite_eq_left hg]
    exact le_rfl
  have hselect : ((Listing.Elimination.select (b := w) n G).run g).2.val ≤ g - 3 := by
    unfold Listing.Elimination.select
    exact (remainingFuel_bind_le _ _ g).trans hgrid
  have hpropose : ((Listing.Elimination.propose w n G).run g).2.val ≤ g - 3 := by
    unfold Listing.Elimination.propose
    exact (remainingFuel_bind_le _ _ g).trans hselect
  unfold Listing.Elimination.proposeAndCertify
  exact (remainingFuel_bind_le _ _ g).trans hpropose

private theorem fuel_spent {m : ℕ} (n w g : ℕ) (G : ZMat m m) (hg : 3 ≤ g) :
    1 ≤ g - ((Listing.Elimination.proposeAndCertify w n G).run g).2.val :=
  Nat.sub_pos_of_lt ((fuel_le_after_grid n w g G hg).trans_lt
    (Nat.sub_lt (by omega) (by decide)))

/-- The quota allows the grid setup to spend three units. -/
theorem quota_ge_three (x : Instance) : 3 ≤ quota x.t x.n x.b := by
  have h : 1 ≤ parameterSum x ^ 8 := Nat.one_le_pow _ _ (by dsimp [parameterSum]; omega)
  change 3 ≤ 64 * parameterSum x ^ 8
  omega

/-- A run of elimination from this quota spends at least one unit of fuel. -/
theorem eliminationFuel_spent {m : ℕ} (n b : ℕ) (G : ZMat m m)
    (hg : 3 ≤ quota m n b) :
    1 ≤ quota m n b - (runWithFuel n b G).2.val := by
  rw [Listing.Elimination.runWithFuel_eq n b G]
  exact fuel_spent n (coeffBits m n b) (quota m n b) G hg

private theorem width_time_product (s : ℕ) :
    6 * ((128 * s^3) * (32 * s^2)^2) = 4096 * s^7 * 192 := by ring

private theorem quota_squared (s : ℕ) : 4096 * s^7 * s^9 = (64 * s^8)^2 := by ring

/-- Each elimination block may use this many instructions at the elimination width. -/
theorem elimination_time_le (x : Instance) (k : ℕ)
    (hk : k ≤ 128 * (x.t + x.n + x.b + 2)^3) :
    k * (bits (eliminationLimit x : ℕ) + 1)^2 ≤ eliminationCost x := by
  let s := parameterSum x
  have hs : 2 ≤ s := by dsimp [s, parameterSum]; omega
  have hs2 : 4 ≤ s^2 := Nat.pow_le_pow_left hs 2
  have hw : bits (eliminationLimit x : ℕ) + 1 ≤ 32 * s^2 := by
    have h := eliminationLimit_bits x
    have hbc : x.bc ≤ 4 * s^2 + 4 := coeffBits_le x
    unfold eliminationWidth at h
    omega
  have hq : (64 * s^8)^2 ≤ x.elimination.bitTime := by
    change (quota x.t x.n x.b)^2 ≤
      Listing.Elimination.setup x.t x.n x.b +
        (quota x.t x.n x.b - (runWithFuel x.n x.b x.G).2.val) *
          (Listing.Elimination.wordBits x.t x.n x.b + 1)^2
    have hqw : quota x.t x.n x.b ≤ Listing.Elimination.wordBits x.t x.n x.b + 1 := by
      unfold Listing.Elimination.wordBits
      omega
    calc
      _ ≤ (Listing.Elimination.wordBits x.t x.n x.b + 1)^2 := Nat.pow_le_pow_left hqw _
      _ = 1 * (Listing.Elimination.wordBits x.t x.n x.b + 1)^2 := by rw [one_mul]
      _ ≤ _ :=
        (Nat.mul_le_mul_right _
          (eliminationFuel_spent x.n x.b x.G (quota_ge_three x))).trans (Nat.le_add_left ..)
  have hp : 192 ≤ s^9 := (show 192 ≤ 2^9 by decide).trans (Nat.pow_le_pow_left hs 9)
  have h : 6 * (k * (bits (eliminationLimit x : ℕ) + 1)^2) ≤ x.elimination.bitTime := calc
    _ ≤ 6 * ((128 * s^3) * (32 * s^2)^2) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul hk (Nat.pow_le_pow_left hw 2))
    _ = 4096 * s^7 * 192 := width_time_product s
    _ ≤ 4096 * s^7 * s^9 := Nat.mul_le_mul_left _ hp
    _ = (64 * s^8)^2 := quota_squared s
    _ ≤ _ := hq
  exact (Nat.le_div_iff_mul_le (show 0 < 6 by decide)).2 (by rwa [Nat.mul_comm])

private theorem eliminationCells_card_le (x : Instance) :
    (Phase.elimination.cells x.t x.n).card ≤ arenaWords x.t x.n := by
  unfold Phase.cells Phase.registerBounds Phase.arrays
  apply le_trans (Finset.card_union_le _ _)
  simp only [Nat.card_Ico, candidateStart]
  let s := x.t + x.n + 2
  have h₂ : 4 ≤ s^2 := Nat.pow_le_pow_left (show 2 ≤ s by dsimp [s]; omega) 2
  have ht : x.t ≤ s := by dsimp [s]; omega
  have ht₂ : x.t^2 ≤ s^2 := Nat.pow_le_pow_left ht 2
  have h₄ : s^2 ≤ s^4 := Nat.pow_le_pow_right (by dsimp [s]; omega) (by decide)
  have hts : x.t ≤ s^2 := (Nat.pow_le_pow_right (by dsimp [s]; omega) (show 1 ≤ 2 by decide)).trans'
    (by simpa using ht)
  change 48 + (eliminationStart x.n + 5 * x.t * x.t + 2 * x.t - eliminationStart x.n) ≤ 128 * s^4
  have he : eliminationStart x.n + 5 * x.t * x.t + 2 * x.t - eliminationStart x.n =
    5 * x.t^2 + 2 * x.t := by simp [Nat.add_assoc, Nat.mul_assoc, pow_two]
  rw [he]
  omega

/-- A configuration satisfying the elimination space invariant fits its space charge. -/
theorem eliminationSpace_le {x : Instance} {c : Config} (h : EliminationSpace x c) :
    space x.input x.size c ≤ eliminationSpaceLimit x := by
  let A := Phase.elimination.cells x.t x.n
  let W := Listing.Elimination.wordBits x.t x.n x.b
  have hsum : ∑ a ∈ c.written ∩ A, cellBits (c.mem a) ≤ A.card * (W + 1) := calc
    _ ≤ ∑ _a ∈ c.written ∩ A, (W + 1) := Finset.sum_le_sum h.2
    _ ≤ _ := by
      simp only [Finset.sum_const, smul_eq_mul]
      exact Nat.mul_le_mul_right _ (Finset.card_le_card Finset.inter_subset_right)
  have hstorage : A.card * (W + 1) ≤ x.elimination.storage := by
    apply (Nat.mul_le_mul_right _ (eliminationCells_card_le x)).trans
    apply Nat.le_trans _ (Nat.le_add_right ..)
    apply Nat.mul_le_mul_right
    exact Nat.le_add_right ..
  have hpart : ∑ a ∈ c.written \ A, cellBits (c.mem a) +
      ∑ a ∈ c.written ∩ A, cellBits (c.mem a) = ∑ a ∈ c.written, cellBits (c.mem a) := by
    rw [← Finset.sum_union (Finset.disjoint_sdiff_inter _ _), Finset.sdiff_union_inter]
  unfold space
  change _ ≤ x.setup.space + x.elimination.storage
  have hsplit := h.1
  change _ + ∑ a ∈ c.written \ A, cellBits (c.mem a) ≤ _ at hsplit
  omega

/-- Writes in the elimination cells that fit the elimination width preserve the space invariant. -/
theorem eliminationSpace_of_agrees {x : Instance} {c c' : Config}
    (h : EliminationSpace x c)
    (ha : Agrees (Phase.elimination.cells x.t x.n) (eliminationLimit x) c c') :
    EliminationSpace x c' := by
  have hout a (hn : a ∉ Phase.elimination.cells x.t x.n) :=
    (ha a).resolve_right (fun he => hn he.1)
  refine ⟨?_, ?_⟩
  · have hw : c'.written \ Phase.elimination.cells x.t x.n =
        c.written \ Phase.elimination.cells x.t x.n := by
      ext a
      simp only [Finset.mem_sdiff]
      by_cases hn : a ∈ Phase.elimination.cells x.t x.n
      · simp [hn]
      · simp [hn, (hout a hn).2]
    unfold space
    dsimp only
    rw [hw]
    refine le_trans ?_ h.1
    unfold space
    simp only
    apply Nat.add_le_add_left
    apply Finset.sum_le_sum
    intro a hm
    rw [(hout a (Finset.mem_sdiff.mp hm).2).1]
  · intro a hm
    rcases ha a with ⟨he, hw⟩ | ⟨-, -, hr⟩
    · rw [he]
      exact h.2 a
        (Finset.mem_inter.mpr ⟨hw.mp (Finset.mem_inter.mp hm).1, (Finset.mem_inter.mp hm).2⟩)
    · exact Nat.add_le_add_right ((bits_le_of_mem hr).trans
        ((eliminationLimit_bits x).trans (eliminationWidth_le x))) 1

/-- A bounded run in the elimination arena gives the time and space of a phase segment. -/
theorem eliminationWithin {x : Instance} {c c' : Config} {k : ℕ}
    (h : Runs listingProgram x.input (eliminationLimit x) (Phase.elimination.cells x.t x.n) c k c')
    (hS : EliminationSpace x c) (hk : k ≤ 128 * (x.t + x.n + x.b + 2)^3) :
    Within listingProgram x.input x.size c k (eliminationCost x) (eliminationSpaceLimit x) c' :=
  ⟨h.iterate, h.defined, h.cost_sum.trans (elimination_time_le x k hk),
    fun j hj => eliminationSpace_le (eliminationSpace_of_agrees hS (h.agrees j hj))⟩

private theorem boundBits_le_inputSpace (x : Instance) :
    boundBits x.B ≤ ∑ a ∈ Finset.range x.size, cellBits (x.input a) := by
  cases h : x.B with
  | none => simp [boundBits]
  | some B =>
    have hmem : 3 ∈ Finset.range x.size := by simp [inputSize]
    apply le_trans _ (Finset.single_le_sum (fun a _ => Nat.zero_le (cellBits (x.input a))) hmem)
    change Nat.clog 2 (2 + B) ≤ cellBits (x.input 3)
    simp only [Instance.input, inputArray_bound, h, Option.elim_some]
    apply (Nat.clog_le_iff_le_pow (by decide)).2
    change 2 + B ≤ 2^(B.size + 1)
    rw [pow_succ]
    have hB := Nat.lt_size_self B
    omega

private theorem setupSpacePoly_le (x : Instance) :
    Setup.spacePoly x.t x.n x.b ≤ quota x.t x.n x.b := by
  let s := parameterSum x
  have hs : 2 ≤ s := by dsimp [s, parameterSum]; omega
  have hs₂ : 4 ≤ s^2 := Nat.pow_le_pow_left hs 2
  have ht : x.t ≤ s := by dsimp [s, parameterSum]; omega
  have hn : x.n ≤ s := by dsimp [s, parameterSum]; omega
  have hb : x.b + 2 ≤ s := by dsimp [s, parameterSum]; omega
  have ht₂ : x.t*x.t ≤ s^2 := by rw [pow_two]; exact Nat.mul_le_mul ht ht
  have hbn : (x.b + 2) * x.n ≤ s^2 := by rw [pow_two]; exact Nat.mul_le_mul hb hn
  have hs' : s ≤ s^2 := by simpa only [pow_one] using
    (Nat.pow_le_pow_right (show 0 < s by omega) (show 1 ≤ 2 by decide))
  have h₁ : 24 + 2 * x.t * x.t + 2 * x.t + x.n ≤ 11 * s^2 := by
    rw [Nat.mul_assoc 2]
    omega
  have h₂ : Listing.Instructions.wordBits x.t x.n x.b + 1 ≤ 11 * s^2 := by
    unfold Listing.Instructions.wordBits Listing.Instructions.coreWidth
    omega
  have h₄ : 2 ≤ s^4 := by
    exact (show 2 ≤ 2^4 by decide).trans (Nat.pow_le_pow_left hs _)
  unfold Setup.spacePoly
  calc
    _ ≤ (11 * s^2) * (11 * s^2) := Nat.mul_le_mul h₁ h₂
    _ = 121 * s^4 := by ring
    _ ≤ (64 * s^4) * s^4 :=
      Nat.mul_le_mul_right _ (show 121 ≤ 64 * s^4 by omega)
    _ = quota x.t x.n x.b := by change _ = 64 * s^8; ring

private theorem eliminationSpace_at_entry {x : Instance} {c : Config}
    (h : space x.input x.size c ≤ x.setup.space) : EliminationSpace x c := by
  have hsetup := Setup.space_le x.n x.D x.B x.G
  have hbound := boundBits_le_inputSpace x
  have hpoly := setupSpacePoly_le x
  refine ⟨?_, ?_⟩
  · apply le_trans _ h
    unfold space
    dsimp only
    exact Nat.add_le_add_left (Finset.sum_le_sum_of_subset Finset.sdiff_subset) _
  · intro a ha
    have hcell := Finset.single_le_sum (f := fun j => cellBits (c.mem j))
      (fun _ _ => Nat.zero_le _) (Finset.mem_inter.mp ha).1
    change x.setup.space ≤ Setup.spacePoly x.t x.n x.b + boundBits x.B at hsetup
    unfold space at h
    unfold Listing.Elimination.wordBits
    omega

private theorem gramWidth_pos (x : Instance) : 0 < x.b :=
  Nat.clog_pos (by decide) (by omega)

private theorem gramCap (x : Instance) : 2 + maxEntry x.G ≤ 2^x.b :=
  Nat.le_pow_clog (by decide) _

private theorem scale_le_coeffBits (x : Instance) : parameterSum x ≤ x.bc := by
  unfold parameterSum Instance.bc coeffBits
  have h := Nat.mul_le_mul_left (4 * (x.t + x.n + 2)) (show 1 ≤ x.b + x.t + 2 by omega)
  have h' := Nat.mul_le_mul_right (x.b + x.t + 2) (show 2 ≤ 4 * (x.t + x.n + 2) by omega)
  rw [Nat.mul_one] at h
  omega

private theorem coeffBits_pos (x : Instance) : 0 < x.bc :=
  lt_of_lt_of_le (by dsimp [parameterSum]; omega) (scale_le_coeffBits x)

private theorem eliminationLimit_slack (x : Instance) :
    (2 : ℤ)^x.bc + 16 * (parameterSum x : ℤ)^2 + 512 ≤ (eliminationLimit x : ℤ) := by
  let p := 2^x.bc
  have hp : 1 ≤ p := Nat.one_le_pow _ _ (by decide)
  have hs : parameterSum x ≤ p := (scale_le_coeffBits x).trans (Nat.lt_two_pow_self.le)
  have hs₂ : parameterSum x ^ 2 ≤ p^2 := Nat.pow_le_pow_left hs 2
  have hp₂ : p ≤ p^2 := by simpa only [pow_one] using
    (Nat.pow_le_pow_right (show 0 < p by omega) (show 1 ≤ 2 by decide))
  have hp₄ : p^2 ≤ p^4 := Nat.pow_le_pow_right (by omega) (by decide)
  have h₁ : p + 16 * parameterSum x ^ 2 + 512 ≤ 529 * p^2 := by omega
  have h₂ : 529 * p^2 < 1024 * p^4 := by omega
  have h₃ : 1024 * p^4 ≤ 2 ^ eliminationWidth x := calc
    _ = 2^(4*x.bc + 10) := by
      rw [pow_add, Nat.mul_comm 4 x.bc, pow_mul, show (2 : ℕ)^10 = 1024 by decide, Nat.mul_comm]
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by unfold eliminationWidth; omega)
  have h : p + 16 * parameterSum x ^ 2 + 512 ≤ eliminationLimit x :=
    Nat.le_sub_one_of_lt (h₁.trans_lt (h₂.trans_le h₃))
  exact_mod_cast h

private theorem doubling_le_limit (x : Instance) {i : ℕ} (hi : i ≤ x.bc) :
    (2 : ℤ)^i ≤ (eliminationLimit x : ℤ) := by
  have h := eliminationLimit_slack x
  have hp : (2 : ℤ)^i ≤ 2^x.bc := pow_le_pow_right₀ (by decide) hi
  have hs : 0 ≤ (parameterSum x : ℤ)^2 := sq_nonneg _
  omega

private theorem counter_le_limit (x : Instance) {i : ℕ} (hi : i ≤ x.bc) :
    (i : ℤ) ≤ eliminationLimit x :=
  (show (i : ℤ) ≤ (2 : ℤ)^i by exact_mod_cast (Nat.lt_two_pow_self (n := i)).le).trans
    (doubling_le_limit x hi)

private abbrev setupWp (x : Instance) := Wp listingProgram x.input
  (eliminationLimit x) (Phase.elimination.cells x.t x.n)

local syntax "setup_fits" (" [" Lean.Parser.Tactic.simpLemma,* "]")? : tactic
local macro_rules
  | `(tactic| setup_fits [$ts,*]) =>
    `(tactic| fits [maximumEntry, workX, gramBitCount, workY, coefficientBits, positiveCap,
      pivotIndex, negativeCap, pivotRowsBase, gramCells, firstTableBase, secondTableBase,
      termsBase, coefficientsBase, candidateBase, fullStackBase, $ts,*])
  | `(tactic| setup_fits) => `(tactic| setup_fits [])

local syntax "setup_norm" (" [" Lean.Parser.Tactic.simpLemma,* "]")? : tactic
local macro_rules
  | `(tactic| setup_norm [$ts,*]) =>
    `(tactic| norm [maximumEntry, workX, gramBitCount, workY, coefficientBits, positiveCap,
      pivotIndex, negativeCap, pivotRowsBase, gramCells, firstTableBase, secondTableBase,
      termsBase, coefficientsBase, candidateBase, fullStackBase, $ts,*])
  | `(tactic| setup_norm) => `(tactic| setup_norm [])

local syntax "setup_cond" (" [" Lean.Parser.Tactic.simpLemma,* "]")? : tactic
local macro_rules
  | `(tactic| setup_cond [$ts,*]) =>
    `(tactic| cond [maximumEntry, workX, gramBitCount, workY, coefficientBits, positiveCap,
      pivotIndex, negativeCap, pivotRowsBase, gramCells, firstTableBase, secondTableBase,
      termsBase, coefficientsBase, candidateBase, fullStackBase, $ts,*])
  | `(tactic| setup_cond) => `(tactic| setup_cond [])

private theorem double_and_count (x : Instance) {p counter i : ℕ} {c : Config}
    (f₁ : listingProgram[c.pc]? = some (.compute .add p (reg p) (reg p)))
    (f₂ : listingProgram[c.pc + 1]? = some (.compute .add counter (reg counter) (lit 1)))
    (hpc : c.mem p = (2 : ℤ)^i) (hc : c.mem counter = i) (hne : counter ≠ p)
    (hp : p ∈ Phase.elimination.cells x.t x.n) (hk : counter ∈ Phase.elimination.cells x.t x.n)
    (hpV : p ≤ eliminationLimit x) (hkV : counter ≤ eliminationLimit x)
    (hi : i + 1 ≤ x.bc) (hcount : (i : ℤ) + 1 ≤ eliminationLimit x)
    {Q : ℕ → Config → Prop}
    (hnext : setupWp x
      { (c.write p ((2 : ℤ)^(i+1))).write counter ((i : ℤ)+1) with pc := c.pc + 1 + 1 }
      (fun t d => Q (t + 1 + 1) d)) :
    setupWp x c Q := by
  have hd : (2 : ℤ)^i + 2^i = 2^(i+1) := by rw [pow_succ]; ring
  have hp₀ := doubling_le_limit x (show i ≤ x.bc by omega)
  have hp₁ := doubling_le_limit x hi
  have hpos₀ : 0 ≤ (2 : ℤ)^i := by positivity
  have hpos₁ : 0 ≤ (2 : ℤ)^(i+1) := by positivity
  refine Wp.compute f₁ (v := (2 : ℤ)^(i+1)) ?_ (by fits [hpc]) hp ?_
  · simp only [reg, Operand.val_memory, hpc, ArithOp.apply, hd]
  refine Wp.compute f₂ (v := (i : ℤ) + 1) ?_ (by fits [Config.write, hne, hc]) hk ?_
  · simp only [reg, lit, Operand.val_memory, Operand.val_const, Config.write,
      Function.update_of_ne hne, hc, ArithOp.apply]
  · exact hnext

private theorem gramLoop (x : Instance) (remaining : ℕ) (i : ℕ) (c : Config)
    (hi : i + remaining + 1 = x.b)
    (hpc : c.pc = Elimination.doubleGram eliminationAt)
    (hp : c.mem workY = (2 : ℤ)^i)
    (hc : c.mem gramBitCount = i)
    (hg : c.mem workX = (2 + maxEntry x.G : ℤ)) :
    setupWp x c (fun k c' => k = 3 * (remaining + 1) ∧
      c'.pc = Elimination.coefficientWidth eliminationAt ∧ c'.mem gramBitCount = x.b ∧
      c'.current = c.current ∧ c'.records = c.records) := by
  have hlabel : (Elimination.doubleGram eliminationAt : ℤ) ≤ 512 := by decide
  induction remaining generalizing i c with
  | zero =>
    have hib : i + 1 = x.b := by omega
    obtain ⟨pc, M, written, records, current⟩ := c
    simp only at hpc hp hc hg
    subst pc
    have hd : (2 : ℤ)^i + 2^i = 2^(i+1) := by rw [pow_succ]; ring
    have hcap := doubling_le_limit x (i := i + 1)
      (by have := scale_le_coeffBits x; dsimp [parameterSum] at this; omega)
    have hge : (2 + maxEntry x.G : ℤ) ≤ (2 : ℤ)^(i+1) := by rw [hib]; exact_mod_cast gramCap x
    have hpos' : 0 < (2 : ℤ)^(i+1) := by positivity
    have hV := eliminationLimit_slack x
    have hs : 0 ≤ (parameterSum x : ℤ)^2 := sq_nonneg _
    have hP : 0 < (2 : ℤ)^x.bc := by positivity
    have hbit : x.b ≤ x.bc := by
      have := scale_le_coeffBits x
      dsimp [parameterSum] at this
      omega
    have hcounter := counter_le_limit x hbit
    refine double_and_count x (p := workY) (counter := gramBitCount)
      (fetch_elimination (i := 4) rfl) (fetch_elimination (i := 5) rfl) hp hc (by decide)
      (by setup_fits [Phase.cells, Phase.registerBounds])
      (by setup_fits [Phase.cells, Phase.registerBounds])
      (by setup_fits) (by setup_fits) (by omega) (by omega) ?_
    setup_norm [hp, hc, hg]
    refine Wp.jumpIf_neg (fetch_elimination (i := 6) rfl)
      (by setup_cond [hp, hg, hd]) (by setup_fits [hp, hg, hd]) ?_
    setup_norm [hp, hg, hd]
    refine Wp.done ?_
    simp [← hib]
  | succ remaining ih =>
    obtain ⟨pc, M, written, records, current⟩ := c
    simp only at hpc hp hc hg
    subst pc
    have hd : (2 : ℤ)^i + 2^i = 2^(i+1) := by rw [pow_succ]; ring
    have hbit : x.b ≤ x.bc := by have := scale_le_coeffBits x; dsimp [parameterSum] at this; omega
    have hcap := doubling_le_limit x (i := i+1) (by omega)
    have hgc := doubling_le_limit x hbit
    have hgcap : (2 + maxEntry x.G : ℤ) ≤ (2 : ℤ)^x.b := by exact_mod_cast gramCap x
    have hlt : (2 : ℤ)^(i+1) < (2 + maxEntry x.G : ℤ) := by
      have hn : i+1 < x.b := by omega
      exact_mod_cast (Nat.pow_lt_of_lt_clog hn)
    have hpos' : 0 < (2 : ℤ)^(i+1) := by positivity
    have hV := eliminationLimit_slack x
    have hs : 0 ≤ (parameterSum x : ℤ)^2 := sq_nonneg _
    have hP : 0 < (2 : ℤ)^x.bc := by positivity
    have hcounter := counter_le_limit x hbit
    refine double_and_count x (p := workY) (counter := gramBitCount)
      (fetch_elimination (i := 4) rfl) (fetch_elimination (i := 5) rfl) hp hc (by decide)
      (by setup_fits [Phase.cells, Phase.registerBounds])
      (by setup_fits [Phase.cells, Phase.registerBounds])
      (by setup_fits) (by setup_fits) (by omega) (by omega) ?_
    setup_norm [hp, hc, hg]
    refine Wp.jumpIf_pos (fetch_elimination (i := 6) rfl)
      (by setup_cond [hp, hg, hd]) (by setup_fits [hp, hg, hd]) ?_
    setup_norm [hp, hg, hd]
    refine Wp.mono (ih (i+1) _ (by omega) rfl (by setup_norm [hp, hd])
      (by setup_norm [hc, Nat.cast_add, Nat.cast_one]) (by setup_norm [hg])) ?_
    rintro k c' ⟨hk, hpc', hb', hcur, hrec⟩
    exact ⟨by omega, hpc', hb', hcur, hrec⟩

private theorem capLoop (x : Instance) (remaining i : ℕ) (c : Config)
    (hi : i + remaining + 1 = x.bc)
    (hpc : c.pc = Elimination.doubleCap eliminationAt)
    (hp : c.mem positiveCap = (2 : ℤ)^i)
    (hc : c.mem pivotIndex = i)
    (hw : c.mem coefficientBits = x.bc) :
    setupWp x c (fun k c' => k = 3 * (remaining + 1) ∧ c'.pc = eliminationAt + 19 ∧
      c'.mem positiveCap = (2 : ℤ)^x.bc ∧ c'.mem gramBitCount = c.mem gramBitCount ∧
      c'.mem coefficientBits = x.bc ∧ c'.current = c.current ∧ c'.records = c.records) := by
  have hlabel : (Elimination.doubleCap eliminationAt : ℤ) ≤ 512 := by decide
  induction remaining generalizing i c with
  | zero =>
    obtain ⟨pc, M, written, records, current⟩ := c
    simp only at hpc hp hc hw
    subst pc
    have hcap := doubling_le_limit x (i := i+1) (by omega)
    have hpos' : 0 < (2 : ℤ)^(i+1) := by positivity
    have hV := eliminationLimit_slack x
    have hs : 0 ≤ (parameterSum x : ℤ)^2 := sq_nonneg _
    have hP : 0 < (2 : ℤ)^x.bc := by positivity
    have hcounter := counter_le_limit x (i := x.bc) le_rfl
    refine double_and_count x (p := positiveCap) (counter := pivotIndex)
      (fetch_elimination (i := 16) rfl) (fetch_elimination (i := 17) rfl) hp hc (by decide)
      (by setup_fits [Phase.cells, Phase.registerBounds])
      (by setup_fits [Phase.cells, Phase.registerBounds])
      (by setup_fits) (by setup_fits) (by omega) (by omega) ?_
    setup_norm [hp, hc, hw]
    refine Wp.jumpIf_neg (fetch_elimination (i := 18) rfl)
      (by setup_cond [hc, hw]) (by setup_fits [hc, hw]) ?_
    setup_norm [hc, hw]
    refine Wp.done ?_
    simp [Function.update_of_ne, show i+1 = x.bc by omega, hw]
  | succ remaining ih =>
    obtain ⟨pc, M, written, records, current⟩ := c
    simp only at hpc hp hc hw
    subst pc
    have hd : (2 : ℤ)^i + 2^i = 2^(i+1) := by rw [pow_succ]; ring
    have hcap := doubling_le_limit x (i := i+1) (by omega)
    have hpos' : 0 < (2 : ℤ)^(i+1) := by positivity
    have hV := eliminationLimit_slack x
    have hs : 0 ≤ (parameterSum x : ℤ)^2 := sq_nonneg _
    have hP : 0 < (2 : ℤ)^x.bc := by positivity
    have hcounter := counter_le_limit x (i := x.bc) le_rfl
    refine double_and_count x (p := positiveCap) (counter := pivotIndex)
      (fetch_elimination (i := 16) rfl) (fetch_elimination (i := 17) rfl) hp hc (by decide)
      (by setup_fits [Phase.cells, Phase.registerBounds])
      (by setup_fits [Phase.cells, Phase.registerBounds])
      (by setup_fits) (by setup_fits) (by omega) (by omega) ?_
    setup_norm [hp, hc, hw]
    refine Wp.jumpIf_pos (fetch_elimination (i := 18) rfl)
      (by setup_cond [hc, hw]) (by setup_fits [hc, hw]) ?_
    setup_norm [hc, hw]
    refine Wp.mono (ih (i+1) _ (by omega) rfl (by setup_norm [hp, hd])
      (by setup_norm [hc, Nat.cast_add, Nat.cast_one]) (by setup_norm [hw])) ?_
    rintro k c' ⟨hk, hpc', hp', hb', hw', hcur, hrec⟩
    exact ⟨by omega, hpc', hp', by simpa using hb', hw', hcur, hrec⟩

private theorem gramStart (x : Instance) (c : Config) (hpc : c.pc = eliminationAt)
    (hm : c.mem maximumEntry = maxEntry x.G) :
    setupWp x c (fun k c' => k = 4 ∧ c'.pc = Elimination.doubleGram eliminationAt ∧
      c'.mem workY = 1 ∧ c'.mem gramBitCount = 0 ∧
      c'.mem workX = 2 + maxEntry x.G ∧ c'.current = c.current ∧ c'.records = c.records) := by
  obtain ⟨pc, M, written, records, current⟩ := c
  simp only at hpc hm
  subst pc
  have hV := eliminationLimit_slack x
  have hs : 0 ≤ (parameterSum x : ℤ)^2 := sq_nonneg _
  have hP : 0 < (2 : ℤ)^x.bc := by positivity
  have hb : x.b ≤ x.bc := by have := scale_le_coeffBits x; dsimp [parameterSum] at this; omega
  have hg : (2 + maxEntry x.G : ℤ) ≤ (eliminationLimit x : ℤ) :=
    (show (2 + maxEntry x.G : ℤ) ≤ (2 : ℤ)^x.b by exact_mod_cast gramCap x).trans
      (doubling_le_limit x hb)
  have hlabel : (Elimination.coefficientWidth eliminationAt : ℤ) ≤ 512 := by decide
  refine Wp.compute (fetch_elimination (i := 0) rfl) rfl
    (by setup_fits [hm]) (by setup_fits [Phase.cells, Phase.registerBounds]) ?_
  setup_norm [hm]
  refine Wp.assign (fetch_elimination (i := 1) rfl)
    (by setup_fits) (by setup_fits [Phase.cells, Phase.registerBounds]) ?_
  setup_norm
  refine Wp.assign (fetch_elimination (i := 2) rfl)
    (by setup_fits) (by setup_fits [Phase.cells, Phase.registerBounds]) ?_
  setup_norm
  refine Wp.jumpIf_neg (fetch_elimination (i := 3) rfl) (by setup_cond) (by setup_fits) ?_
  setup_norm
  refine Wp.done ?_
  simp

private theorem capStart (x : Instance) (c : Config)
    (hpc : c.pc = Elimination.coefficientWidth eliminationAt) (hb : c.mem gramBitCount = x.b) :
    setupWp x c (fun k c' => k = 9 ∧ c'.pc = Elimination.doubleCap eliminationAt ∧
      c'.mem positiveCap = 1 ∧ c'.mem pivotIndex = 0 ∧ c'.mem coefficientBits = x.bc ∧
      c'.mem gramBitCount = x.b ∧ c'.current = c.current ∧ c'.records = c.records) := by
  obtain ⟨pc, M, written, records, current⟩ := c
  simp only at hpc hb
  subst pc
  have hV := eliminationLimit_slack x
  have hS : 0 ≤ (parameterSum x : ℤ)^2 := sq_nonneg _
  have hP : 0 < (2 : ℤ)^x.bc := by positivity
  have hs : (parameterSum x : ℤ) ≤ (parameterSum x : ℤ)^2 := by
    have hs' : (2 : ℤ) ≤ parameterSum x := by simp [parameterSum]; omega
    nlinarith
  have hh : (x.t : ℤ) + x.n + x.b + 2 = (parameterSum x : ℤ) := by simp [parameterSum]
  have hsmall := hh.trans_le hs
  have hprod : ((x.t : ℤ) + x.n + 2) * ((x.b : ℤ) + x.t + 2) ≤ (parameterSum x : ℤ)^2 := by
    rw [pow_two]
    apply mul_le_mul <;> (try simp only [parameterSum, Nat.cast_add, Nat.cast_ofNat]) <;> omega
  have hnon : 0 ≤ ((x.t : ℤ) + x.n + 2) * ((x.b : ℤ) + x.t + 2) :=
    mul_nonneg (by omega) (by omega)
  refine Wp.compute (fetch_elimination (i := 7) rfl) rfl
    (by setup_fits [Instance.input, inputArray_height, inputArray_width])
    (by setup_fits [Phase.cells, Phase.registerBounds]) ?_
  setup_norm [Instance.input, inputArray_height, inputArray_width]
  refine Wp.compute (fetch_elimination (i := 8) rfl) rfl
    (by setup_fits [Instance.input, inputArray_height, inputArray_width])
    (by setup_fits [Phase.cells, Phase.registerBounds]) ?_
  setup_norm [Instance.input, inputArray_height, inputArray_width]
  refine Wp.compute (fetch_elimination (i := 9) rfl) rfl
    (by setup_fits [hb, Instance.input, inputArray_height])
    (by setup_fits [Phase.cells, Phase.registerBounds]) ?_
  setup_norm [hb, Instance.input, inputArray_height]
  refine Wp.compute (fetch_elimination (i := 10) rfl) rfl
    (by setup_fits [hb, Instance.input, inputArray_height])
    (by setup_fits [Phase.cells, Phase.registerBounds]) ?_
  setup_norm [hb, Instance.input, inputArray_height]
  refine Wp.compute (fetch_elimination (i := 11) rfl) rfl
    (by setup_fits [hb, Instance.input, inputArray_height, inputArray_width])
    (by setup_fits [Phase.cells, Phase.registerBounds]) ?_
  setup_norm [hb, Instance.input, inputArray_height, inputArray_width]
  refine Wp.compute (fetch_elimination (i := 12) rfl) rfl
    (by setup_fits) (by setup_fits [Phase.cells, Phase.registerBounds]) ?_
  setup_norm
  refine Wp.compute (fetch_elimination (i := 13) rfl) rfl
    (by setup_fits) (by setup_fits [Phase.cells, Phase.registerBounds]) ?_
  setup_norm
  refine Wp.assign (fetch_elimination (i := 14) rfl)
    (by setup_fits) (by setup_fits [Phase.cells, Phase.registerBounds]) ?_
  setup_norm
  refine Wp.assign (fetch_elimination (i := 15) rfl)
    (by setup_fits) (by setup_fits [Phase.cells, Phase.registerBounds]) ?_
  setup_norm
  refine Wp.done ?_
  simp (disch := decide) only [Function.update_self, Function.update_of_ne, hb, and_true, true_and]
  unfold Instance.bc coeffBits
  push_cast
  ring

/-- The cells set after the coefficient cap is computed. -/
private def SetupBases (x : Instance) (c : Config) : Prop :=
  c.mem Reg.negativeCap = -(2 : ℤ)^x.bc ∧
  c.mem Reg.gramCells = x.t * x.t ∧ c.mem Reg.pivotRowsBase = eliminationStart x.n ∧
  c.mem Reg.firstTableBase = eliminationStart x.n + x.t ∧
  c.mem Reg.secondTableBase = eliminationStart x.n + x.t + 2 * x.t * x.t ∧
  c.mem Reg.termsBase = eliminationStart x.n + x.t + 4 * x.t * x.t ∧
  c.mem Reg.coefficientsBase = eliminationStart x.n + 2 * x.t + 4 * x.t * x.t ∧
  c.mem Reg.candidateBase = candidateStart x.t x.n ∧
  c.mem Reg.fullStackBase = fullStackStart x.t x.n

private theorem basesRun (x : Instance) (c : Config)
    (hpc : c.pc = eliminationAt + 19) (hb : c.mem gramBitCount = x.b)
    (hw : c.mem coefficientBits = x.bc) (hp : c.mem positiveCap = (2 : ℤ)^x.bc) :
    setupWp x c (fun k c' => k = 13 ∧ c'.pc = Elimination.selectPivots eliminationAt ∧
      c'.mem gramBitCount = x.b ∧ c'.mem coefficientBits = x.bc ∧
      c'.mem positiveCap = (2 : ℤ)^x.bc ∧ SetupBases x c' ∧
      c'.current = c.current ∧ c'.records = c.records) := by
  obtain ⟨pc, M, written, records, current⟩ := c
  simp only at hpc hb hw hp
  subst pc
  have hV := eliminationLimit_slack x
  have hS : 0 ≤ (parameterSum x : ℤ)^2 := sq_nonneg _
  have hP : 0 < (2 : ℤ)^x.bc := by positivity
  have hs : (parameterSum x : ℤ) ≤ (parameterSum x : ℤ)^2 := by
    have hs' : (2 : ℤ) ≤ parameterSum x := by simp [parameterSum]; omega
    nlinarith
  have hnn : (x.n : ℤ) * x.n ≤ (parameterSum x : ℤ)^2 := by
    rw [pow_two]
    apply mul_le_mul <;> (try simp only [parameterSum, Nat.cast_add, Nat.cast_ofNat]) <;> omega
  have htt : (x.t : ℤ) * x.t ≤ (parameterSum x : ℤ)^2 := by
    rw [pow_two]
    apply mul_le_mul <;> (try simp only [parameterSum, Nat.cast_add, Nat.cast_ofNat]) <;> omega
  have htn : (x.t : ℤ) * x.n ≤ (parameterSum x : ℤ)^2 := by
    rw [pow_two]
    apply mul_le_mul <;> (try simp only [parameterSum, Nat.cast_add, Nat.cast_ofNat]) <;> omega
  have hn : (x.n : ℤ) ≤ (parameterSum x : ℤ)^2 := by
    exact (show (x.n : ℤ) ≤ parameterSum x by
      simp only [parameterSum, Nat.cast_add, Nat.cast_ofNat]; omega).trans hs
  have ht : (x.t : ℤ) ≤ (parameterSum x : ℤ)^2 := by
    exact (show (x.t : ℤ) ≤ parameterSum x by
      simp only [parameterSum, Nat.cast_add, Nat.cast_ofNat]; omega).trans hs
  have hnn0 : 0 ≤ (x.n : ℤ) * x.n := mul_nonneg (by omega) (by omega)
  have htt0 : 0 ≤ (x.t : ℤ) * x.t := mul_nonneg (by omega) (by omega)
  have htn0 : 0 ≤ (x.t : ℤ) * x.n := mul_nonneg (by omega) (by omega)
  refine Wp.compute (fetch_elimination (i := 19) rfl) rfl
    (by setup_fits [hp]) (by setup_fits [Phase.cells, Phase.registerBounds]) ?_
  setup_norm [hp]
  refine Wp.compute (fetch_elimination (i := 20) rfl) rfl
    (by setup_fits [Instance.input, inputArray_width])
    (by setup_fits [Phase.cells, Phase.registerBounds]) ?_
  setup_norm [Instance.input, inputArray_width]
  refine Wp.compute (fetch_elimination (i := 21) rfl) rfl
    (by setup_fits) (by setup_fits [Phase.cells, Phase.registerBounds]) ?_
  setup_norm
  refine Wp.compute (fetch_elimination (i := 22) rfl) rfl
    (by setup_fits) (by setup_fits [Phase.cells, Phase.registerBounds]) ?_
  setup_norm
  refine Wp.compute (fetch_elimination (i := 23) rfl) rfl
    (by setup_fits [Instance.input, inputArray_height])
    (by setup_fits [Phase.cells, Phase.registerBounds]) ?_
  setup_norm [Instance.input, inputArray_height]
  refine Wp.compute (fetch_elimination (i := 24) rfl) rfl
    (by setup_fits [Instance.input, inputArray_height])
    (by setup_fits [Phase.cells, Phase.registerBounds]) ?_
  setup_norm [Instance.input, inputArray_height]
  refine Wp.compute (fetch_elimination (i := 25) rfl) rfl
    (by setup_fits) (by setup_fits [Phase.cells, Phase.registerBounds]) ?_
  setup_norm
  refine Wp.compute (fetch_elimination (i := 26) rfl) rfl
    (by setup_fits) (by setup_fits [Phase.cells, Phase.registerBounds]) ?_
  setup_norm
  refine Wp.compute (fetch_elimination (i := 27) rfl) rfl
    (by setup_fits) (by setup_fits [Phase.cells, Phase.registerBounds]) ?_
  setup_norm
  refine Wp.compute (fetch_elimination (i := 28) rfl) rfl
    (by setup_fits [Instance.input, inputArray_height])
    (by setup_fits [Phase.cells, Phase.registerBounds]) ?_
  setup_norm [Instance.input, inputArray_height]
  refine Wp.compute (fetch_elimination (i := 29) rfl) rfl
    (by setup_fits) (by setup_fits [Phase.cells, Phase.registerBounds]) ?_
  setup_norm
  refine Wp.compute (fetch_elimination (i := 30) rfl) rfl
    (by setup_fits [Instance.input, inputArray_height, inputArray_width])
    (by setup_fits [Phase.cells, Phase.registerBounds]) ?_
  setup_norm [Instance.input, inputArray_height, inputArray_width]
  refine Wp.compute (fetch_elimination (i := 31) rfl) rfl
    (by setup_fits) (by setup_fits [Phase.cells, Phase.registerBounds]) ?_
  setup_norm
  refine Wp.done ?_
  simp (disch := decide) only [SetupBases, Function.update_self, Function.update_of_ne, hb, hw, hp,
    eliminationStart, candidateStart, fullStackStart, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat,
    zero_sub, and_true, true_and, negativeCap,
    pivotRowsBase, gramCells, firstTableBase, secondTableBase, termsBase, coefficientsBase,
    candidateBase, fullStackBase]
  constructor
  · ring_nf
  · ring_nf
    simp

private theorem setupRun (x : Instance) (c : Config) (hpc : c.pc = eliminationAt)
    (hm : c.mem maximumEntry = maxEntry x.G) :
    setupWp x c (fun k c' => k = 26 + 3 * x.b + 3 * x.bc ∧
      c'.pc = Elimination.selectPivots eliminationAt ∧ c'.mem gramBitCount = x.b ∧
      c'.mem coefficientBits = x.bc ∧ c'.mem positiveCap = (2 : ℤ)^x.bc ∧
      SetupBases x c' ∧ c'.current = c.current ∧ c'.records = c.records) := by
  obtain ⟨b, hb⟩ : ∃ b, b + 1 = x.b := ⟨x.b - 1, by have := gramWidth_pos x; omega⟩
  obtain ⟨w, hw⟩ : ∃ w, w + 1 = x.bc := ⟨x.bc - 1, by have := coeffBits_pos x; omega⟩
  apply (gramStart x c hpc hm).bind
  rintro k₁ c₁ ⟨rfl, hp₁, hy₁, hb₁, hx₁, hc₁, hr₁⟩
  apply (gramLoop x b 0 c₁ (by omega) hp₁ (by simpa using hy₁) (by simpa using hb₁) hx₁).bind
  rintro k₂ c₂ ⟨rfl, hp₂, hb₂, hc₂, hr₂⟩
  apply (capStart x c₂ hp₂ hb₂).bind
  rintro k₃ c₃ ⟨rfl, hp₃, hy₃, hk₃, hw₃, hb₃, hc₃, hr₃⟩
  apply (capLoop x w 0 c₃ (by omega) hp₃ (by simpa using hy₃) (by simpa using hk₃) hw₃).bind
  rintro k₄ c₄ ⟨rfl, hp₄, hy₄, hb₄, hw₄, hc₄, hr₄⟩
  apply (basesRun x c₄ hp₄ (hb₄.trans hb₃) hw₄ hy₄).mono
  rintro k₅ c₅ ⟨rfl, hp₅, hb₅, hw₅, hy₅, hs₅, hc₅, hr₅⟩
  exact ⟨by omega, hp₅, hb₅, hw₅, hy₅, hs₅,
    hc₅.trans (hc₄.trans (hc₃.trans (hc₂.trans hc₁))),
    hr₅.trans (hr₄.trans (hr₃.trans (hr₂.trans hr₁)))⟩

private theorem setup_computes_le (x : Instance) :
    26 + 3 * x.b + 3 * x.bc ≤ 128 * parameterSum x ^ 3 := by
  have hb : x.b ≤ parameterSum x := by dsimp [parameterSum]; omega
  have hw := coeffBits_le x
  have hs : 2 ≤ parameterSum x := by dsimp [parameterSum]; omega
  have h₁ : parameterSum x ≤ parameterSum x^3 := by
    simpa only [pow_one] using
      Nat.pow_le_pow_right (show 0 < parameterSum x by omega) (show 1 ≤ 3 by decide)
  have h₂ : parameterSum x^2 ≤ parameterSum x^3 := Nat.pow_le_pow_right (by omega) (by decide)
  have h₃ : 1 ≤ parameterSum x^3 := Nat.one_le_pow _ _ (by omega)
  omega

/-- The setup establishes the coefficient caps and array bases before pivot selection. -/
theorem eliminationSetup (x : Instance) : EliminationSetupContract x := by
  intro c hpc hs hspace
  have hm : c.mem maximumEntry = maxEntry x.G := by simpa using hs.1
  obtain ⟨k, c', h, hk, hp, hb, hw, hcap, hbases, hcur, hrec⟩ := setupRun x c hpc hm
  have hS := eliminationSpace_at_entry hspace
  have ha := h.iterate ▸ h.agrees k le_rfl
  have hkeep a (hlo : a < 56) : c'.mem a = c.mem a := by
    apply ((ha a).resolve_right (fun e => ?_)).1
    have hh := e.1
    simp only [Phase.cells, Phase.registerBounds, Phase.arrays, Finset.mem_union,
      Finset.mem_Ico, eliminationStart] at hh
    omega
  have hs' : FirstSetupState x c' := by
    unfold FirstSetupState at hs ⊢
    rw [hkeep maximumEntry (by decide), hkeep maxDiagonal (by decide),
      hkeep Reg.nonnegative (by decide), hkeep entryLimit (by decide)]
    exact hs
  refine ⟨k, c', eliminationWithin h hS (hk ▸ setup_computes_le x), ?_⟩
  refine ⟨?_, eliminationSpace_of_agrees hS ha, hcur, hrec, hp, trivial⟩
  exact ⟨hs', hb, hw, hcap, hbases⟩

end HadamardCount.Listing.Machine
