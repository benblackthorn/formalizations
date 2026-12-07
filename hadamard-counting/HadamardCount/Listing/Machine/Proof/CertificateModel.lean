/-
Copyright (c) 2026 Benedek Blackthorn. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HadamardCount.Listing.Machine.Contracts
import HadamardCount.Listing.Machine.Proof.EliminationSetup
import HadamardCount.Listing.Machine.Input

/-!
# Certificate check model and resource bounds

This module defines the cell set, integer bounds, functional acceptance predicate and
basic tests for the certificate phase of elimination.
-/

public section

namespace HadamardCount.Listing.Machine

open Code Reg
open scoped BigOperators

namespace Certificate
/-! ## Memory cells and integer bounds -/

/-- Maximum integer magnitude allowed during the certificate-check phase. -/
abbrev magnitude (x : Instance) : ℕ := 2 ^ (2 * x.bc + 12)
/-- Program address reached when all certificate checks succeed. -/
abbrev accept : ℕ := Code.Elimination.accepted eliminationAt

/-- Base memory address of the temporary certificate-term array. -/
@[expose]
def termBase (x : Instance) : ℕ :=
  eliminationStart x.n + x.t + 4 * x.t * x.t

private theorem coeffBase_eq (x : Instance) : coefficientArrayStart x = termBase x + x.t := by
  simp only [coefficientArrayStart, termBase]
  omega

/-- Register addresses writable by the certificate-check loops. -/
@[expose]
def registers : Finset ℕ :=
  {workX, workY, tableRow, tableColumn, workZ, tableOffset, workA, workC, gramEntry,
    scaledGramEntry, certificateSum}

/-- All memory cells writable by the certificate-check phase. -/
@[expose]
def cells (x : Instance) : Finset ℕ :=
  registers ∪ Finset.Ico (termBase x) (termBase x + x.t)

/-- Prefix of `listingProgram` containing the first setup and elimination blocks. -/
@[expose, irreducible]
def phaseProgram : Program := listingProgram.take fullSetupAt

/-- Weakest-precondition execution predicate for the certificate-check phase. -/
abbrev Run (x : Instance) (c : Config) (Q : ℕ → Config → Prop) : Prop :=
  Wp phaseProgram x.input (magnitude x) (cells x) c Q

/-- Exit postcondition branching to `pc` with `post` when `good` holds, or to rejection. -/
@[expose]
def Exit (pc : ℕ) (good : Prop) (post : Config → Prop) (c : Config) : Prop :=
  (good ∧ c.pc = pc ∧ post c) ∨ (¬good ∧ c.pc = eliminationRejectAt)

/-- The certificate check tail of the elimination block, starting at offset 166. -/
@[expose]
def certTail : Program :=
  [
    .jumpIf .le (reg denominator) (lit 0) (Code.Elimination.rejected eliminationAt),
    .jumpIf .gt (reg rank) (inp 1) (Code.Elimination.rejected eliminationAt)
  ] ++
  Code.Elimination.startLoop tableRow (reg rank)
    (Code.Elimination.startGramCertificate eliminationAt) ++
  Code.Elimination.checkAll (reg rank) (Code.Elimination.distinctPair eliminationAt)
    (Code.Elimination.distinctRow eliminationAt)
    ([
      .load workX (offsets 0 pivotRowsBase tableRow),
      .load workY (offsets 0 pivotRowsBase tableColumn),
      .jumpIf .ne (reg workX) (reg workY) (Code.Elimination.nextDistinctPair eliminationAt),
      .jumpIf .ne (reg tableRow) (reg tableColumn) (Code.Elimination.rejected eliminationAt),
    ]) ++
  Code.Elimination.startLoop tableRow (inp 0) (Code.Elimination.accepted eliminationAt) ++
  Code.Elimination.checkAll (inp 0) (Code.Elimination.certificateCell eliminationAt)
    (Code.Elimination.certificateRow eliminationAt)
    ([
      .compute .mul workX (reg tableRow) (inp 0),
      .loadInput gramEntry (offsets 4 workX tableColumn)
      ] ++
    Code.Elimination.checked gramEntry (Code.Elimination.rejected eliminationAt) ++
      [
      .compute .mul scaledGramEntry (reg denominator) (reg gramEntry)
      ] ++
    Code.Elimination.checked scaledGramEntry (Code.Elimination.rejected eliminationAt) ++
    Code.Elimination.startLoop workA (reg rank) (Code.Elimination.startTermSum eliminationAt) ++
      [
      .compute .mul tableOffset (reg tableRow) (reg rank),
      .compute .add tableOffset (reg tableOffset) (reg workA),
      .load workC (offsets 0 coefficientsBase tableOffset),
      .load workX (offsets 0 pivotRowsBase workA),
      .compute .mul workX (reg workX) (inp 0),
      .loadInput gramEntry (offsets 4 workX tableColumn)
      ] ++
    Code.Elimination.checked gramEntry (Code.Elimination.rejected eliminationAt) ++
      [
      .compute .mul workZ (reg workC) (reg gramEntry)
      ] ++
    Code.Elimination.checked workZ (Code.Elimination.rejected eliminationAt) ++
      [
      .store (offsets 0 termsBase workA) (reg workZ)
      ] ++
    Code.Elimination.nextLoop workA (reg rank) (Code.Elimination.certificateTerm eliminationAt) ++
    Code.Elimination.dotSum (Code.Elimination.addTerm eliminationAt)
      (Code.Elimination.checkCertificateCell eliminationAt)
      (Code.Elimination.rejected eliminationAt) ++
      [
      .jumpIf .ne (reg scaledGramEntry) (reg certificateSum)
        (Code.Elimination.rejected eliminationAt)
      ]) ++
  [
    .jump pivotCopyAt,
    .jump fullSetupAt
  ]

/-- The certificate check tail has 54 instructions. -/
theorem certTail_length : certTail.length = 54 := by
  unfold certTail
  simp only [Code.Elimination.startLoop, Code.Elimination.nextLoop, Code.Elimination.checkAll,
    Code.Elimination.checked, Code.Elimination.dotSum, List.length_append]
  rfl

private theorem certTail_split :
    ∃ pre : Program, pre.length = 166 ∧ eliminationBlock = pre ++ certTail := by
  have h : ∃ pre : Program, eliminationBlock = pre ++ certTail := by
    unfold eliminationBlock Code.Elimination.code certTail
    iterate 5 apply suffix_snoc
    exact ⟨_, rfl⟩
  rcases h with ⟨pre, heq⟩
  refine ⟨pre, ?_, heq⟩
  have hlen := eliminationBlock_length
  rw [heq, List.length_append, certTail_length] at hlen
  omega

private theorem fetch (i : ℕ) {ins : Instruction} (hi : i < eliminationBlock.length)
    (h : eliminationBlock[i]? = some ins) :
    phaseProgram[eliminationAt + i]? = some ins := by
  have hlt : eliminationAt + i < fullSetupAt := by
    rw [fullSetupAt_eq]
    rw [eliminationBlock_length] at hi
    change 41 + i < 261
    omega
  unfold phaseProgram
  rw [List.getElem?_take_of_lt hlt]
  exact elimination_placed.fetch h

private theorem fetch_tail (i j : ℕ) (hj : j = i - 166) (hge : 166 ≤ i)
    (hi : j < certTail.length) :
    phaseProgram[eliminationAt + i]? = some (certTail[j]'hi) := by
  obtain ⟨pre, hlen, heq⟩ := certTail_split
  have hlt : i < eliminationBlock.length := by
    rw [heq, List.length_append, hlen]
    omega
  have h1 : eliminationBlock[i]? = (pre ++ certTail)[i]? :=
    congrArg (fun p : Program => p[i]?) heq
  have h2 : (pre ++ certTail)[i]? = certTail[i - pre.length]? :=
    List.getElem?_append_right (by omega)
  have h3 : certTail[i - pre.length]? = certTail[j]? := by rw [hlen, ← hj]
  exact fetch i hlt (h1.trans (h2.trans (h3.trans (List.getElem?_eq_getElem hi))))

theorem fetch_at (i : ℕ) (hi : i - 166 < 54) (hge : 166 ≤ i := by decide) :
    phaseProgram[eliminationAt + i]? = some (certTail[i - 166]'(certTail_length ▸ hi)) :=
  fetch_tail i (i - 166) rfl hge (certTail_length ▸ hi)

private theorem cap_ge (x : Instance) : parameterSum x ≤ coefficientCap x := by
  have h : parameterSum x ≤ x.bc := by
    have h₁ : 2 ≤ x.t + x.n + 2 := by omega
    have h₂ : 2 ≤ x.b + x.t + 2 := by omega
    change x.t + x.n + x.b + 2 ≤ 4 * (x.t + x.n + 2) * (x.b + x.t + 2) + 4
    nlinarith
  exact h.trans (Nat.le_of_lt Nat.lt_two_pow_self)

private theorem cap_square (x : Instance) :
    magnitude x = 4096 * coefficientCap x * coefficientCap x := by
  change 2 ^ (2 * x.bc + 12) = 4096 * 2 ^ x.bc * 2 ^ x.bc
  rw [show 2 * x.bc + 12 = x.bc + x.bc + 12 by omega, pow_add, pow_add]
  ring

theorem index_bound (x : Instance) :
    (candidateStart x.t x.n + 1024 : ℕ) ≤ magnitude x := by
  have h := cap_ge x
  unfold parameterSum at h
  have ht : x.t ≤ coefficientCap x := by omega
  have hn : x.n ≤ coefficientCap x := by omega
  have hc : 2 ≤ coefficientCap x := by omega
  have htt := Nat.mul_le_mul ht ht
  have hnn := Nat.mul_le_mul hn hn
  have hcc : coefficientCap x ≤ coefficientCap x * coefficientCap x :=
    Nat.le_mul_of_pos_right _ (by omega)
  have hone : 1 ≤ coefficientCap x * coefficientCap x := by omega
  rw [cap_square]
  unfold candidateStart eliminationStart
  simp only [Nat.mul_assoc]
  nlinarith only [htt, hnn, hcc, hone, hc, ht]

private theorem index_fits (x : Instance) :
    (candidateStart x.t x.n + 1024 : ℕ) ≤ (magnitude x : ℤ) := by
  exact_mod_cast index_bound x

theorem wide_cap (x : Instance) : coefficientCap x ≤ magnitude x := by
  rw [cap_square,
    show 4096 * coefficientCap x * coefficientCap x =
      coefficientCap x * (4096 * coefficientCap x) by ac_rfl]
  have hc : 0 < coefficientCap x := by positivity
  exact Nat.le_mul_of_pos_right _ (Nat.mul_pos (by decide) hc)

theorem small_iff {x : Instance} {v : ℤ} :
    v.natAbs ≤ coefficientCap x ↔ -(coefficientCap x : ℤ) ≤ v ∧ v ≤ coefficientCap x := by
  omega

theorem small_wide {x : Instance} {v : ℤ} (h : v.natAbs ≤ coefficientCap x) :
    -(magnitude x : ℤ) ≤ v ∧ v ≤ magnitude x := by
  have := wide_cap x
  omega

theorem product_wide {x : Instance} {v w : ℤ}
    (hv : v.natAbs ≤ coefficientCap x) (hw : w.natAbs ≤ coefficientCap x) :
    -(magnitude x : ℤ) ≤ v * w ∧ v * w ≤ magnitude x := by
  have hh := Nat.mul_le_mul hv hw
  rw [← Int.natAbs_mul] at hh
  rw [cap_square]
  have h : coefficientCap x * coefficientCap x ≤ 4096 * coefficientCap x * coefficientCap x := by
    rw [Nat.mul_assoc]
    omega
  omega

theorem sum_wide {x : Instance} {v w : ℤ}
    (hv : v.natAbs ≤ coefficientCap x) (hw : w.natAbs ≤ coefficientCap x) :
    -(magnitude x : ℤ) ≤ v + w ∧ v + w ≤ magnitude x := by
  have h := (Int.natAbs_add_le v w).trans (Nat.add_le_add hv hw)
  rw [cap_square]
  have hc := cap_ge x
  unfold parameterSum at hc
  have hc' : coefficientCap x ≤ coefficientCap x * coefficientCap x :=
    Nat.le_mul_of_pos_right _ (by omega)
  rw [Nat.mul_assoc]
  omega

theorem registers_below (x : Instance) : ∀ r ∈ registers, r < termBase x := by
  intro r hr
  simp only [registers, Finset.mem_insert, Finset.mem_singleton] at hr
  unfold termBase eliminationStart
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    norm_num [workX, workY, tableRow, tableColumn, workZ, tableOffset, workA, workC,
      gramEntry, scaledGramEntry, certificateSum] <;> omega

private theorem cells_subset (x : Instance) :
    cells x ⊆ Phase.elimination.cells x.t x.n := by
  intro a ha
  simp only [cells, Phase.cells, Phase.registerBounds, Phase.arrays, Finset.mem_union,
    Finset.mem_Ico] at ha ⊢
  rcases ha with h | h
  · left
    simp only [registers, Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  · right
    unfold termBase at h
    unfold candidateStart
    simp only [Nat.mul_assoc] at h ⊢
    omega

private theorem low_address_outside_cells (x : Instance) {a : ℕ}
    (h : a ∉ registers) (ha : a < 132) : a ∉ cells x := by
  simp only [cells, Finset.mem_union, Finset.mem_Ico, not_or]
  exact ⟨h, by unfold termBase eliminationStart; omega⟩

private theorem rows_outside {x : Instance} {a : ℕ} (ha : a < x.t) :
    eliminationStart x.n + a ∉ cells x := by
  simp only [cells, Finset.mem_union, Finset.mem_Ico, not_or]
  refine ⟨?_, by unfold termBase; omega⟩
  intro hr
  have h : ∀ r ∈ registers, r < 132 := by decide
  have := h _ hr
  unfold eliminationStart at this
  omega

private theorem coeff_outside (x : Instance) (a : ℕ) : coefficientArrayStart x + a ∉ cells x := by
  rw [coeffBase_eq]
  simp only [cells, Finset.mem_union, Finset.mem_Ico, not_or]
  exact ⟨fun h => by have := registers_below x _ h; omega, by omega⟩

private theorem mem_eq {x : Instance} {c c' : Config}
    (h : Agrees (cells x) (magnitude x) c c') {a : ℕ} (ha : a ∉ cells x) :
    c'.mem a = c.mem a := (h a).resolve_right (fun h' => ha h'.1) |>.1

theorem keep_state {x : Instance} {c c' : Config}
    (h : Agrees (cells x) (magnitude x) c c') (hs : EliminationState x c) :
    EliminationState x c' := by
  have hreg : ∀ a, a ∉ registers → a < 132 → c'.mem a = c.mem a :=
    fun _ hg ha => mem_eq h (low_address_outside_cells x hg ha)
  rcases hs with ⟨⟨he, hd, hn, hl⟩, hb, hc, hp, hm, hg, hr, h₁, h₂, ht, hf, hca, hst⟩
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    rwa [hreg _ (by decide) (by decide)]

theorem keep_plan {x : Instance} {c c' : Config} {P : Plan x.t}
    (h : Agrees (cells x) (magnitude x) c c') (hs : EliminationState x c)
    (hrank : P.r ≤ x.t) (hp : planCells.Holds P c.mem) : planCells.Holds P c'.mem := by
  have hr : c'.mem rank = c.mem rank :=
    mem_eq h (low_address_outside_cells x (by decide) (by decide))
  have hd : c'.mem denominator = c.mem denominator :=
    mem_eq h (low_address_outside_cells x (by decide) (by decide))
  have hb : c'.mem pivotRowsBase = c.mem pivotRowsBase :=
    mem_eq h (low_address_outside_cells x (by decide) (by decide))
  have hc : c'.mem coefficientsBase = c.mem coefficientsBase :=
    mem_eq h (low_address_outside_cells x (by decide) (by decide))
  have hrows : c.mem pivotRowsBase = (eliminationStart x.n : ℕ) := hs.2.2.2.2.2.2.1
  have hcoeff : c.mem coefficientsBase = (coefficientArrayStart x : ℕ) := by
    simpa [coefficientArrayStart, Nat.cast_add, Nat.cast_mul] using hs.2.2.2.2.2.2.2.2.2.2.1
  rcases hp with ⟨hpr, hpd, hr0, hc0, hrow, hnum⟩
  refine ⟨hr.trans hpr, hd.trans hpd, hb ▸ hr0, hc ▸ hc0, ?_, ?_⟩
  · intro a
    change c'.mem ((c'.mem pivotRowsBase).toNat + a.val) = _
    rw [hb, hrows, Int.toNat_natCast, mem_eq h (rows_outside (a.isLt.trans_le hrank))]
    simpa [planCells, hrows] using hrow a
  · intro i a
    change c'.mem ((c'.mem coefficientsBase).toNat + P.r * i.val + a.val) = _
    rw [hc, hcoeff, Int.toNat_natCast, Nat.add_assoc, mem_eq h (coeff_outside x _)]
    simpa only [planCells, hcoeff, Int.toNat_natCast, Nat.add_assoc] using hnum i a

/-! ## Acceptance in the functional model -/

private theorem word_eq_some {b : ℕ} {v : ℤ} {w : Elimination.Word b} :
    EliminationOption.word b v = some w ↔ v = w.val := by
  cases w with
  | mk z hz =>
    constructor
    · intro h
      unfold EliminationOption.word at h
      split at h
      · exact congrArg Subtype.val (Option.some.inj h)
      · simp at h
    · intro h
      subst v
      simp [EliminationOption.word, hz]

private theorem word_ok {b : ℕ} {v : ℤ} (h : v.natAbs ≤ 2 ^ b) :
    EliminationOption.word b v = some ⟨v, h⟩ :=
  word_eq_some.mpr rfl

private theorem word_fail {b : ℕ} {v : ℤ} (h : ¬v.natAbs ≤ 2 ^ b) :
    EliminationOption.word b v = none := by simp [EliminationOption.word, h]

private theorem map_words {α : Type} {b : ℕ} (f : α → ℤ) (l : List α)
    (ws : List (Elimination.Word b)) :
    (l.mapM fun a => EliminationOption.word b (f a)) = some ws ↔
      ws.map Subtype.val = l.map f := by
  induction l generalizing ws with
  | nil =>
    cases ws <;> simp
  | cons a l ih =>
    cases hw : EliminationOption.word b (f a) with
    | none =>
      have hbad : ¬(f a).natAbs ≤ 2 ^ b := by
        intro h
        rw [word_ok h] at hw
        contradiction
      cases ws with
      | nil => simp [List.mapM_cons, hw]
      | cons w ws =>
        constructor
        · simp [List.mapM_cons, hw]
        · intro he
          have hz := (List.cons.inj he).1
          exact (hbad (hz ▸ w.property)).elim
    | some v =>
      have hv := word_eq_some.mp hw
      cases hp : l.mapM (fun a => EliminationOption.word b (f a)) with
      | none =>
        cases ws with
        | nil => simp [List.mapM_cons, hw, hp]
        | cons w ws =>
          constructor
          · simp [List.mapM_cons, hw, hp]
          · intro he
            have := (ih ws).mpr (List.cons.inj he).2
            rw [hp] at this
            contradiction
      | some vs =>
        have hvs := (ih vs).mp hp
        have inj : Function.Injective
            (List.map (Subtype.val : Elimination.Word b → ℤ)) :=
          List.map_injective_iff.mpr (fun _ _ => Subtype.ext)
        rw [List.mapM_cons, hw, hp]
        change some (v :: vs) = some ws ↔ _
        rw [Option.some.injEq, List.map_cons, show l.map f = vs.map Subtype.val from hvs.symm,
          hv, ← List.map_cons, inj.eq_iff, eq_comm]

private theorem map_words_exists {α : Type} {b : ℕ} (f : α → ℤ) (l : List α) :
    (∃ ws, (l.mapM fun a => EliminationOption.word b (f a)) = some ws) ↔
      ∀ a ∈ l, (f a).natAbs ≤ 2 ^ b := by
  induction l with
  | nil => simp
  | cons a l ih =>
    by_cases h : (f a).natAbs ≤ 2 ^ b
    · cases he : l.mapM (fun a => EliminationOption.word b (f a)) with
      | none =>
        simp only [he, reduceCtorEq, exists_const, false_iff] at ih
        simpa [List.mapM_cons, word_ok h, he, h] using ih
      | some ws =>
        have htail := ih.mp ⟨ws, he⟩
        simpa [List.mapM_cons, word_ok h, he, h] using htail
    · simp [List.mapM_cons, word_fail h, h]

/-- Sum of the suffix of `l` starting at index `k`. -/
@[expose]
def suffix (l : List ℤ) (k : ℕ) : ℤ := (l.drop k).sum

/-- Every nonempty suffix sum of `l` has absolute value at most `2 ^ b`. -/
@[expose]
def SumsFit (b : ℕ) (l : List ℤ) : Prop :=
  ∀ k < l.length, (suffix l k).natAbs ≤ 2 ^ b

private theorem sumsFit_cons {b : ℕ} {v : ℤ} {l : List ℤ} :
    SumsFit b (v :: l) ↔ (v + l.sum).natAbs ≤ 2 ^ b ∧ SumsFit b l := by
  constructor
  · intro h
    exact ⟨h 0 (by simp), fun k hk => h (k + 1) (by simpa using hk)⟩
  · rintro ⟨h, hl⟩ (_ | k) hk
    · exact h
    · exact hl k (by simpa using hk)

open Classical in
private theorem checkedSums {b : ℕ} (ws : List (Elimination.Word b)) :
    let l := ws.map Subtype.val
    ws.reverse.foldlM
      (fun (s w : Elimination.Word b) => EliminationOption.word b (w.val + s.val))
      (Elimination.Word.zero b) =
        if SumsFit b l then EliminationOption.word b l.sum else none := by
  classical
  induction ws with
  | nil => simp [SumsFit, Elimination.Word.zero, EliminationOption.word]
  | cons w ws ih =>
    dsimp only at ih ⊢
    simp only [List.map_cons, List.reverse_cons, List.foldlM_append, List.foldlM_cons,
      List.foldlM_nil]
    rw [ih]
    by_cases h : SumsFit b (ws.map Subtype.val)
    · have htail : (ws.map Subtype.val).sum.natAbs ≤ 2 ^ b := by
        generalize ws.map Subtype.val = l at h ⊢
        cases l
        · simp
        · exact h 0 (by simp)
      rw [ite_eq_left h, word_ok htail]
      simp only [bind, Option.bind_some, List.sum_cons, sumsFit_cons, h, and_true]
      split
      · rw [word_ok ‹_›]; rfl
      · rw [word_fail ‹_›]; rfl
    · rw [ite_eq_right h]
      simp only [bind, Option.bind_none, sumsFit_cons, h, and_false, ite_false]

/-- The `a`-th product term in the `(i, j)` Gram certificate equation for plan `P`. -/
abbrev term {x : Instance} (P : Plan x.t) (i j : Fin x.t) (a : Fin P.r) : ℤ :=
  P.coeff i a * x.G (P.row a) j

/-- List of all pivot product terms in the `(i, j)` Gram certificate equation for plan `P`. -/
@[expose]
def terms {x : Instance} (P : Plan x.t) (i j : Fin x.t) : List ℤ :=
  (List.finRange P.r).map (term (x := x) P i j)

theorem terms_length {x : Instance} (P : Plan x.t) (i j : Fin x.t) :
    (terms (x := x) P i j).length = P.r := by simp [terms]

theorem suffix_last {x : Instance} (P : Plan x.t) (i j : Fin x.t) :
    suffix (terms (x := x) P i j) P.r = 0 := by
  unfold suffix
  rw [List.drop_eq_nil_iff.mpr (terms_length P i j).le]
  rfl

theorem suffix_step {x : Instance} (P : Plan x.t) (i j : Fin x.t) (a : Fin P.r) :
    suffix (terms (x := x) P i j) a.val =
      term (x := x) P i j a + suffix (terms (x := x) P i j) (a.val + 1) := by
  unfold suffix
  rw [List.drop_eq_getElem_cons (by simpa only [terms_length] using a.isLt)]
  simp [terms]

/-- The `(i, j)` Gram certificate equation and coefficient bounds hold for plan `P`. -/
@[expose]
def Equation (x : Instance) (P : Plan x.t) (i j : Fin x.t) : Prop :=
  (P.den * x.G i j).natAbs ≤ coefficientCap x ∧
    (∀ a : Fin P.r, (term (x := x) P i j a).natAbs ≤ coefficientCap x) ∧
    SumsFit x.bc (terms (x := x) P i j) ∧
    P.den * x.G i j = suffix (terms (x := x) P i j) 0

private theorem certificateCell_iff {x : Instance} {P : Plan x.t} (i j : Fin x.t) :
    EliminationOption.certificateCell (b := x.bc) x.G P i j = some () ↔ Equation x P i j := by
  classical
  have hfun : (fun a : Fin P.r =>
      (EliminationOption.word x.bc (x.G (P.row a) j)).bind fun ga =>
        EliminationOption.word x.bc (P.coeff i a * ga.val)) =
      (fun a => EliminationOption.word x.bc (term (x := x) P i j a)) := by
    funext a
    rw [word_ok (gramEntry_le_coefficientCap x (P.row a) j)]
    rfl
  unfold EliminationOption.certificateCell Equation
  rw [word_ok (gramEntry_le_coefficientCap x i j)]
  simp only [bind, Option.bind_some]
  rw [hfun]
  by_cases hl : (P.den * x.G i j).natAbs ≤ coefficientCap x
  · rw [word_ok hl]
    simp only [Option.bind_some, hl, true_and]
    by_cases ht : ∀ a : Fin P.r, (term (x := x) P i j a).natAbs ≤ coefficientCap x
    · obtain ⟨ws, hw⟩ := (map_words_exists (b := x.bc) _ _).mpr (fun a _ => ht a)
      rw [hw]
      have hws : ws.map Subtype.val = terms (x := x) P i j :=
        (map_words (b := x.bc) _ _ _).mp hw
      simp only [Option.bind_some, ht]
      rw [checkedSums, hws]
      by_cases hs : SumsFit x.bc (terms (x := x) P i j)
      · have hsum : (terms (x := x) P i j).sum.natAbs ≤ coefficientCap x := by
          generalize terms (x := x) P i j = l at hs ⊢
          cases l
          · simp
          · exact hs 0 (by simp)
        rw [ite_eq_left hs, word_ok hsum]
        simp only [Option.bind_some, hs, true_and, suffix, List.drop_zero]
        split <;> simp_all
      · rw [ite_eq_right hs]
        simp [hs]
    · have hw : ((List.finRange P.r).mapM fun a =>
          EliminationOption.word x.bc (term (x := x) P i j a)) = none := by
        apply Option.eq_none_iff_forall_ne_some.mpr
        intro w hw
        exact ht (fun a => (map_words_exists (b := x.bc) _ _).mp ⟨w, hw⟩ a (by simp))
      simp [hw, ht]
  · rw [word_fail hl]
    simp [hl]

private theorem forM_ok {α : Type} (l : List α) (f : α → Option PUnit) :
    forM l f = some PUnit.unit ↔ ∀ a ∈ l, f a = some PUnit.unit := by
  induction l with
  | nil => simp
  | cons a l ih =>
    cases he : f a with
    | none => simp [List.forM_cons, he]
    | some u =>
      cases u
      simp [List.forM_cons, he, ih]

/-- Distinctness condition for pivot row pair `(i, j)` in plan `P`. -/
@[expose]
def PairOK {t : ℕ} (P : Plan t) (i j : Fin P.r) : Prop :=
  P.row i = P.row j → i = j

/-- Full acceptance condition verified by the certificate-check phase for plan `P`. -/
@[expose]
def Good (x : Instance) (P : Plan x.t) : Prop :=
  (0 < P.den ∧ P.r ≤ x.n) ∧ (∀ i j, PairOK P i j) ∧ (∀ i j, Equation x P i j)

open Classical in
theorem certificate_value (x : Instance) (z : Elimination.BareissRun x.t x.bc) :
    (optionElimination x).certificate z =
      if Good x z.plan then some z.plan else none := by
  classical
  change EliminationOption.certificate x.n x.G z = _
  let d : Option Unit := forM (List.finRange z.plan.r) fun i =>
      forM (List.finRange z.plan.r) fun j =>
        if z.plan.row i = z.plan.row j ∧ i ≠ j then none else some ()
  let g : Option Unit := forM (List.finRange x.t) fun i =>
      forM (List.finRange x.t) fun j =>
        EliminationOption.certificateCell (b := x.bc) x.G z.plan i j
  have hd : d = some () ↔ ∀ i j, PairOK z.plan i j := by
    simp [d, forM_ok, PairOK, not_and]
  have hg : g = some () ↔ ∀ i j, Equation x z.plan i j := by
    simp [g, forM_ok, certificateCell_iff]
  change (if !(decide (0 < z.plan.den ∧ z.plan.r ≤ x.n)) then none
    else d.bind fun _ => g.bind fun _ => some z.plan) = _
  by_cases h : 0 < z.plan.den ∧ z.plan.r ≤ x.n
  · simp only [Good, h, decide_true, Bool.not_true, Bool.false_eq_true, ite_false, true_and,
      ← hd, ← hg]
    cases d <;> cases g <;> simp
  · simp [Good, h]

/-! ## Tests of the denominator, rank and pivot rows -/

theorem constant_fits (x : Instance) (v : ℤ) (hv : -1024 ≤ v ∧ v ≤ 1024) :
    -(magnitude x : ℤ) ≤ v ∧ v ≤ magnitude x := by
  have := index_fits x
  omega

theorem dimension_fits (x : Instance) :
    (x.t : ℤ) ≤ magnitude x ∧ (x.n : ℤ) ≤ magnitude x := by
  have hc := cap_ge x
  have hw := wide_cap x
  unfold parameterSum at hc
  omega

theorem write_register {x : Instance} {a : ℕ} (h : a ∈ registers) : a ∈ cells x :=
  Finset.mem_union_left _ h

theorem pc_eq {c : Config} {p : ℕ} (h : c.pc = p) : {c with pc := p} = c := by
  cases c
  simp_all

theorem run_agrees {x : Instance} {c : Config} {Q : ℕ → Config → Prop}
    (h : Run x c Q) :
    Run x c fun k c' => Q k c' ∧ Agrees (cells x) (magnitude x) c c' := by
  obtain ⟨k, c', hrun, hpost⟩ := h
  exact ⟨k, c', hrun, hpost, hrun.iterate ▸ hrun.agrees k le_rfl⟩

/-- Invariant holding `EliminationState` and the stored plan `P` across certificate checks. -/
structure Fixed (x : Instance) (P : Plan x.t) (c : Config) : Prop where
  state : EliminationState x c
  plan : planCells.Holds P c.mem

theorem Fixed.move {x : Instance} {P : Plan x.t} {c c' : Config}
    (h : Fixed x P c) (short : P.r ≤ x.t) (ha : Agrees (cells x) (magnitude x) c c') :
    Fixed x P c' :=
  ⟨keep_state ha h.state, keep_plan ha h.state short h.plan⟩

theorem Fixed.rank {x : Instance} {P : Plan x.t} {c : Config} (h : Fixed x P c) :
    c.mem rank = P.r := h.plan.1

theorem Fixed.den {x : Instance} {P : Plan x.t} {c : Config} (h : Fixed x P c) :
    c.mem denominator = P.den := h.plan.2.1

theorem Fixed.pos {x : Instance} {P : Plan x.t} {c : Config} (h : Fixed x P c) :
    c.mem positiveCap = (coefficientCap x : ℤ) := by exact_mod_cast h.state.2.2.2.1

theorem Fixed.neg {x : Instance} {P : Plan x.t} {c : Config} (h : Fixed x P c) :
    c.mem negativeCap = -(coefficientCap x : ℤ) := by exact_mod_cast h.state.2.2.2.2.1

theorem Fixed.rowBase {x : Instance} {P : Plan x.t} {c : Config} (h : Fixed x P c) :
    c.mem pivotRowsBase = (eliminationStart x.n : ℤ) := h.state.2.2.2.2.2.2.1

theorem Fixed.coeffBase {x : Instance} {P : Plan x.t} {c : Config} (h : Fixed x P c) :
    c.mem coefficientsBase = (coefficientArrayStart x : ℕ) := by
  exact_mod_cast h.state.2.2.2.2.2.2.2.2.2.2.1

theorem Fixed.termBase {x : Instance} {P : Plan x.t} {c : Config} (h : Fixed x P c) :
    c.mem termsBase = (Certificate.termBase x : ℕ) := by
  exact_mod_cast h.state.2.2.2.2.2.2.2.2.2.1

theorem Fixed.row {x : Instance} {P : Plan x.t} {c : Config} (h : Fixed x P c)
    (a : Fin P.r) :
    c.mem (eliminationStart x.n + a.val) = (P.row a).val := by
  simpa only [planCells, h.rowBase, Int.toNat_natCast] using h.plan.2.2.2.2.1 a

theorem Fixed.coeff {x : Instance} {P : Plan x.t} {c : Config} (h : Fixed x P c)
    (i : Fin x.t) (a : Fin P.r) :
    c.mem (coefficientArrayStart x + (P.r * i.val + a.val)) = P.coeff i a := by
  simpa only [planCells, h.coeffBase, Int.toNat_natCast, Nat.add_assoc] using h.plan.2.2.2.2.2 i a

/-- Bounds on the rank, denominator and coefficients of a candidate plan `P`. -/
structure PlanBounds (x : Instance) (P : Plan x.t) : Prop where
  short : P.r ≤ x.t
  den : P.den.natAbs ≤ coefficientCap x
  coeff : ∀ i a, (P.coeff i a).natAbs ≤ coefficientCap x

/-- Predicate asserting that register `r` holds natural number `i`. -/
@[expose]
def IndexAt (r i : ℕ) (c : Config) : Prop := c.mem r = (i : ℕ)

/-- Predicate asserting that `tableRow` holds `i` and `tableColumn` holds `j`. -/
@[expose]
def PairAt (i j : ℕ) (c : Config) : Prop :=
  IndexAt tableRow i c ∧ IndexAt tableColumn j c

theorem static_upper {x : Instance} {v : ℤ} (h : v ≤ 1024) :
    v ≤ (magnitude x : ℤ) := (constant_fits x 1024 (by decide)).2.trans' h

theorem inRange_with_static_upper {x : Instance} {zs : List ℤ}
    (h : (1024 : ℤ) ≤ (magnitude x : ℤ) → InRange (magnitude x) zs) :
    InRange (magnitude x) zs :=
  h (static_upper le_rfl)

theorem elimination_label : eliminationAt = 41 := rfl

/-- Simplify the listed operands and prove their range conditions. -/
local macro "cert_fits" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| (
    refine inRange_with_static_upper fun _ => ?_
    simp (disch := first | assumption | decide | omega) only [
       inRange_cons, inRange_nil, Operand.ints_memory, Operand.ints_const,
       Operand.ints_input, Operand.val_memory, Operand.val_const, Operand.val_input,
       Address.ints_two, Function.update_self, Function.update_of_ne,
       List.cons_append, List.nil_append, List.singleton_append, and_true, true_and,
       workX, workY, workZ, workA, workC, tableRow, tableColumn, tableOffset, rank,
       denominator, positiveCap, negativeCap, pivotRowsBase, coefficientsBase, termsBase,
       scaledGramEntry, gramEntry, certificateSum, eliminationRejectAt, accept, elimination_label,
       Code.Elimination.rejected, Code.Elimination.accepted, Code.Elimination.nextDistinctPair,
       Code.Elimination.startGramCertificate, Code.Elimination.certificateTerm,
       Code.Elimination.startTermSum, Code.Elimination.addTerm,
       Code.Elimination.checkCertificateCell, Nat.reduceAdd, Nat.cast_ofNat, $ts,*]
    <;> split_ands
    <;> omega))

local macro "cert_cond" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| first
    | rfl
    | (simp (disch := first | assumption | decide | omega) only [Comparison.holds,
        Function.update_self, Function.update_of_ne, Operand.val_memory, Operand.val_const,
        Operand.val_input, decide_eq_true_eq, decide_eq_false_iff_not, $ts,*] <;> omega))

local macro "cert_norm" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| simp (disch := first | assumption | decide | omega) only [Config.write,
    Operand.val_memory, Operand.val_const, Operand.val_input, Function.update_self,
    Function.update_of_ne, Function.update_idem, Address.val_two, Address.val_one, Address.val,
    Option.elim, add_zero, zero_add, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat,
    decide_eq_true_eq, $ts,*])

local macro "cert_yes" idx:num "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| (
    refine Wp.jumpIf_pos (fetch_at $idx (by decide))
      (by cert_cond [$ts,*]) (by cert_fits [$ts,*]) ?_
    try cert_norm [$ts,*]))

local macro "cert_no" idx:num "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| (
    refine Wp.jumpIf_neg (fetch_at $idx (by decide))
      (by cert_cond [$ts,*]) (by cert_fits [$ts,*]) ?_
    try cert_norm [$ts,*]))

local macro "cert_load" idx:num "(" a:term ")" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| (
    refine Wp.load (a := $a) (fetch_at $idx (by decide))
      (by cert_norm [$ts,*]) (by cert_fits [$ts,*]) (write_register (by decide)) ?_
    try cert_norm [$ts,*]))

theorem tests {x : Instance} {P : Plan x.t} {c : Config}
    (hp : c.pc = Code.Elimination.checkDenominator eliminationAt)
    (h : Fixed x P c) (hw : PlanBounds x P) :
    Run x c fun k c' =>
      k ≤ 2 ∧ Exit (eliminationAt + 168) (0 < P.den ∧ P.r ≤ x.n) (fun _ => True) c' := by
  have hdn := small_wide hw.den
  have ⟨ht, hn⟩ := dimension_fits x
  have hr := hw.short
  have hi : x.input 1 = (x.n : ℕ) := inputArray_width x.n x.D x.B x.G
  rw [← pc_eq hp]
  by_cases hd : 0 < P.den
  · cert_no 166 [h.den]
    by_cases hn' : P.r ≤ x.n
    · cert_no 167 [h.rank, hi]
      exact Wp.done ⟨by decide, Or.inl ⟨⟨hd, hn'⟩, rfl, trivial⟩⟩
    · cert_yes 167 [h.rank, hi]
      exact Wp.done ⟨by decide, Or.inr ⟨fun h => hn' h.2, rfl⟩⟩
  · cert_yes 166 [h.den]
    exact Wp.done ⟨by decide, Or.inr ⟨fun h => hd h.1, rfl⟩⟩

theorem pivot_row_address (x : Instance) {a : ℕ} (ha : a ≤ x.t) :
    (eliminationStart x.n + a : ℕ) ≤ candidateStart x.t x.n + 1024 := by
  unfold candidateStart
  omega

theorem distinct_test {x : Instance} {P : Plan x.t} {c : Config}
    (i j : Fin P.r) (hp : c.pc = Code.Elimination.distinctPair eliminationAt)
    (h : Fixed x P c) (hw : PlanBounds x P) (hij : PairAt i.val j.val c) :
    Run x c fun k c' =>
      k ≤ 4 ∧ Exit (Code.Elimination.nextDistinctPair eliminationAt) (PairOK P i j)
        (PairAt i.val j.val) c' := by
  obtain ⟨hi, hj⟩ := hij
  change c.mem tableRow = (i.val : ℤ) at hi
  change c.mem tableColumn = (j.val : ℤ) at hj
  have ⟨ht, _⟩ := dimension_fits x
  have hi₁ := i.isLt
  have hj₁ := j.isLt
  have hi₂ := (P.row i).isLt
  have hj₂ := (P.row j).isLt
  have hr := hw.short
  have hai : (eliminationStart x.n + i.val : ℕ) ≤ (magnitude x : ℤ) :=
    by exact_mod_cast (pivot_row_address x (i.isLt.le.trans hw.short)).trans (index_bound x)
  have haj : (eliminationStart x.n + j.val : ℕ) ≤ (magnitude x : ℤ) :=
    by exact_mod_cast (pivot_row_address x (j.isLt.le.trans hw.short)).trans (index_bound x)
  have habase : (eliminationStart x.n : ℤ) ≤ magnitude x := by
    exact_mod_cast (pivot_row_address x (a := 0) (Nat.zero_le _)).trans (index_bound x)
  have hloc : eliminationStart x.n + j.val ≠ workX := by
    unfold eliminationStart
    change 132 + _ + _ ≠ 56
    omega
  rw [← pc_eq hp]
  cert_load 171 (eliminationStart x.n + i.val) [h.rowBase, hi, h.row i, Nat.cast_add]
  cert_load 172 (eliminationStart x.n + j.val) [h.rowBase, hj, h.row j, Nat.cast_add,
    Function.update_of_ne hloc]
  by_cases he : P.row i = P.row j
  · have he' : ((P.row i).val : ℤ) = (P.row j).val := by rw [he]
    cert_no 173 [he']
    by_cases hij : i = j
    · subst j
      cert_no 174 [hi, hj]
      exact Wp.done ⟨by decide, Or.inl ⟨fun _ => rfl, rfl, hi, hj⟩⟩
    · have hn : i.val ≠ j.val := fun eq => hij (Fin.ext eq)
      cert_yes 174 [hi, hj]
      exact Wp.done ⟨by decide, Or.inr ⟨fun ok => hij (ok he), rfl⟩⟩
  · have hn : (P.row i).val ≠ (P.row j).val := fun eq => he (Fin.ext eq)
    cert_yes 173 []
    exact Wp.done ⟨by decide, Or.inl ⟨fun eq => (he eq).elim, rfl, hi, hj⟩⟩

theorem success_exit (x : Instance) {c : Config} (hp : c.pc = accept) :
    Run x c fun k c' => k = 1 ∧ c'.pc = pivotCopyAt := by
  rw [← pc_eq hp]
  exact Wp.jump (fetch_at 218 (by decide))
    (constant_fits x pivotCopyAt (by rw [pivotCopyAt_eq]; decide)).2 (Wp.done ⟨rfl, rfl⟩)

theorem failure_exit (x : Instance) {c : Config} (hp : c.pc = eliminationRejectAt) :
    Run x c fun k c' => k = 1 ∧ c'.pc = fullSetupAt := by
  rw [← pc_eq hp]
  exact Wp.jump (fetch_at 219 (by decide))
    (constant_fits x fullSetupAt (by rw [fullSetupAt_eq]; decide)).2 (Wp.done ⟨rfl, rfl⟩)

/-! ## The cost of the certificate check -/

private theorem bits_bound (x : Instance) : bits (magnitude x) + 1 ≤ 2 * x.bc + 14 := by
  change (magnitude x).size + 1 ≤ _
  have h : (magnitude x).size ≤ 2 * x.bc + 13 := by
    apply Nat.size_le.mpr
    change (2 : ℕ) ^ (2 * x.bc + 12) < 2 ^ (2 * x.bc + 13)
    exact Nat.pow_lt_pow_right (by decide) (by omega)
  omega

private theorem phase_width (x : Instance) :
    bits (magnitude x) + 1 ≤ Elimination.wordBits x.t x.n x.b + 1 := by
  have h := bits_bound x
  change _ ≤ 64 + Elimination.quota x.t x.n x.b + 4 * x.bc + x.t + x.n + x.b + 1
  omega

theorem within_elimination_space {x : Instance} {c c' : Config}
    (ha : Agrees (cells x) (magnitude x) c c') (h : EliminationSpace x c) :
    EliminationSpace x c' := by
  let A := Phase.elimination.cells x.t x.n
  have hw : c'.written \ A = c.written \ A := by
    ext a
    simp only [Finset.mem_sdiff]
    rcases ha a with ⟨_, hmem⟩ | ⟨hm, _, _⟩
    · rw [hmem]
    · have hA := cells_subset x hm
      exact ⟨fun ha' => (ha'.2 hA).elim, fun ha' => (ha'.2 hA).elim⟩
  refine ⟨?_, ?_⟩
  · unfold space
    rw [show c'.written \ Phase.elimination.cells x.t x.n =
      c.written \ Phase.elimination.cells x.t x.n from hw]
    refine (Nat.add_le_add_left ?_ _).trans h.1
    apply le_of_eq
    apply Finset.sum_congr rfl
    intro a ha'
    rw [mem_eq ha (fun hc => (Finset.mem_sdiff.mp ha').2 (cells_subset x hc))]
  · intro a hm
    rcases ha a with ⟨he, hi⟩ | ⟨_, _, hfit⟩
    · rw [he]
      exact h.2 a (Finset.mem_inter.mpr
        ⟨hi.mp (Finset.mem_inter.mp hm).1, (Finset.mem_inter.mp hm).2⟩)
    · exact (Nat.add_le_add_right (bits_le_of_mem hfit) 1).trans (phase_width x)

private theorem spent_at_grid {m b : ℕ} (n : ℕ) (G : ZMat m m) (q : ℕ) (hq : 3 ≤ q) :
    ((Elimination.proposeAndCertify b n G).run q).2.val ≤ q - 3 := by
  let a := Elimination.instr 3 fun _ =>
    if h : m ≤ m ∧ m ≤ 2 * m then some (PLift.up h) else none
  calc
    _ ≤ ((Elimination.propose b n G).run q).2.val :=
      remainingFuel_bind_le (Elimination.propose b n G) _ q
    _ ≤ ((Elimination.select (b := b) n G).run q).2.val :=
      remainingFuel_bind_le (Elimination.select (b := b) n G) _ q
    _ ≤ ((Elimination.grid m m (Elimination.inputWord (b := b) G)).run q).2.val :=
      remainingFuel_bind_le (Elimination.grid m m (Elimination.inputWord (b := b) G)) _ q
    _ ≤ (a.run q).2.val := remainingFuel_bind_le a _ q
    _ = q - 3 := by simp [a, Elimination.instr, hq]

private theorem chargeAtBits {m : ℕ} (n b : ℕ) (G : ZMat m m) :
    Elimination.wordCharge m n b ≤ (Elimination.certifiedPlanAtBits n b G).bitTime := by
  let q := Elimination.quota m n b
  have hq : 3 ≤ q := by
    change 3 ≤ 64 * (m + n + b + 2) ^ 8
    have : 0 < (m + n + b + 2) ^ 8 := by positivity
    omega
  have hspent := spent_at_grid (m := m) (b := Elimination.coeffBits m n b) n G q hq
  have hval : (Elimination.runWithFuel n b G).2.val =
      ((Elimination.proposeAndCertify (Elimination.coeffBits m n b) n G).run q).2.val := by
    rw [Elimination.runWithFuel_eq]
  have fuel_ge (a b : ℕ) (ha : 3 ≤ a) (hab : b ≤ a - 3) : 1 ≤ a - b := by omega
  have h : 1 ≤ q - (Elimination.runWithFuel n b G).2.val :=
    fuel_ge q _ hq (hval.le.trans hspent)
  change _ ≤ Elimination.setup m n b +
    (q - (Elimination.runWithFuel n b G).2.val) * Elimination.wordCharge m n b
  calc
    _ ≤ (q - (Elimination.runWithFuel n b G).2.val) * Elimination.wordCharge m n b := by
      simpa only [one_mul] using Nat.mul_le_mul_right (Elimination.wordCharge m n b) h
    _ ≤ _ := Nat.le_add_left _ _

private theorem wordCharge_le (x : Instance) :
    Elimination.wordCharge x.t x.n x.b ≤ x.elimination.bitTime :=
  chargeAtBits x.n x.b x.G

theorem time_bound (x : Instance) (k : ℕ) (hk : k ≤ 128 * (x.t + 1) ^ 3) :
    k * (bits (magnitude x) + 1) ^ 2 ≤ eliminationCost x := by
  let s := parameterSum x
  have hs : 2 ≤ s := by unfold s parameterSum; omega
  have hcb : x.bc ≤ 5 * s ^ 2 := by
    have h := Nat.mul_le_mul
      (show x.t + x.n + 2 ≤ s by unfold s parameterSum; omega)
      (show x.b + x.t + 2 ≤ s by unfold s parameterSum; omega)
    have h₀ : 4 ≤ s * s := Nat.mul_le_mul hs hs
    change 4 * (x.t + x.n + 2) * (x.b + x.t + 2) + 4 ≤ _
    nlinarith only [h, h₀]
  have hs2 : 4 ≤ s ^ 2 := by simpa [pow_two] using Nat.mul_le_mul hs hs
  have hbits := bits_bound x
  have hb : bits (magnitude x) + 1 ≤ 14 * s ^ 2 := by omega
  have hks : k ≤ 128 * s ^ 3 :=
    hk.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
      (show x.t + 1 ≤ s by unfold s parameterSum; omega) _))
  have hw : 64 * s ^ 8 ≤ Elimination.wordBits x.t x.n x.b + 1 := by
    unfold Elimination.wordBits Elimination.quota s parameterSum
    omega
  apply (Nat.le_div_iff_mul_le (by decide : 0 < 6)).2
  calc
    _ ≤ (128 * s ^ 3) * (14 * s ^ 2) ^ 2 * 6 :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul hks (Nat.pow_le_pow_left hb _))
    _ = 150528 * s ^ 7 := by ring
    _ ≤ (4096 * s ^ 9) * s ^ 7 := by
      refine Nat.mul_le_mul_right _ ?_
      have hh := Nat.mul_le_mul_left 4096 (Nat.pow_le_pow_left hs 9)
      exact le_trans (by decide : 150528 ≤ 4096 * 2 ^ 9) hh
    _ = (64 * s ^ 8) ^ 2 := by ring
    _ ≤ Elimination.wordCharge x.t x.n x.b := Nat.pow_le_pow_left hw _
    _ ≤ _ := wordCharge_le x

end Certificate

end HadamardCount.Listing.Machine
