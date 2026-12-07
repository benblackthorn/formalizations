/-
Copyright (c) 2026 Benedek Blackthorn. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HadamardCount.Listing.Machine.Method
public import HadamardCount.Statements.ListingRun
import HadamardCount.Listing.Machine.Proof.FirstSetupProof
import HadamardCount.Listing.Machine.Proof.LeafCheck
import HadamardCount.Listing.Machine.Proof.NodeTest
import HadamardCount.Listing.Machine.Proof.Output
import HadamardCount.Listing.Machine.Proof.PivotCopyProof
import HadamardCount.Listing.Machine.Proof.SearchProof
import HadamardCount.Listing.Machine.Proof.SecondSetupProof
import HadamardCount.Listing.Machine.Proof.TraceScan
import HadamardCount.Listing.Machine.Refinement
import HadamardCount.Listing.Machine.Theorem

/-!
# Row-scan entries in the initialized listing run

The search starts with the empty prefix. A scan visits its direct children in decreasing
radix order. Each later scan entry before the caller resumes extends the current
passing prefix through one of those children.
-/

public section

namespace HadamardCount.Listing.Machine

open Code Code.Search Reg Instructions
open scoped Function

local notation "fullBody" => (fullSearchAt + Code.Search.fullStart.length)
local notation "pivotBody" => (pivotSearchAt + Code.Search.pivotStart.length)

local notation "atStep" I:arg c:arg j:arg => (next listingProgram I)^[j] c

private theorem ListingSteps.advance {I : ℕ → ℤ} {c z : Config} {k j : ℕ}
    (h : ListingSteps I c k z) (hj : j < k) :
    (atStep I c (j + 1)).pc ∈ ScanTrace.successors (atStep I c j).pc := by
  obtain ⟨a, ha⟩ := Option.ne_none_iff_exists'.mp (h.2 j hj)
  rw [show j + 1 = j.succ by rfl, Function.iterate_succ_apply', next_of_step ha]
  exact ScanTrace.successor_of_step ha

private theorem ListingSteps.tail {I : ℕ → ℤ} {c z : Config} {k j : ℕ}
    (h : ListingSteps I c k z) (hj : j ≤ k) : ListingSteps I (atStep I c j) (k - j) z := by
  constructor
  · rw [← iterate_shift, Nat.add_sub_of_le hj, h.1]
  · intro i hi
    rw [← iterate_shift]
    exact h.2 _ (by omega)

/-- A set of addresses closed under the executed steps contains the whole segment. -/
private theorem ListingSteps.stay {I : ℕ → ℤ} {c z : Config} {k : ℕ} {safe : ℕ → Prop}
    (h : ListingSteps I c k z) (hstart : safe c.pc)
    (closed : ∀ j < k, safe (atStep I c j).pc →
      ∀ a ∈ ScanTrace.successors (atStep I c j).pc, safe a) :
    ∀ j ≤ k, safe (atStep I c j).pc := by
  intro j
  induction j with
  | zero => exact fun _ => hstart
  | succ j ih =>
    intro hj
    exact closed j (by omega) (ih (by omega)) _ (h.advance (by omega))

private theorem successors_nil (a : ℕ) (ha : listingProgram.length ≤ a) :
    ScanTrace.successors a = [] := by
  unfold ScanTrace.successors
  rw [List.getElem?_eq_none ha]

private theorem listingProgram_length : listingProgram.length = 602 := by
  unfold listingProgram
  simp only [List.length_append, firstSetupBlock, eliminationBlock, fullSetupBlock,
    pivotSetupBlock, pivotCopyBlock, fullSearchBlock, pivotSearchBlock, leafBlock,
    elimination_code_length, Search.fullCode, Search.pivotCode]
  rfl

private def instSucc (pc : ℕ) : Option Instruction → List ℕ
  | some (.jump target) => [target]
  | some (.jumpIf _ _ _ target) => [target, pc + 1]
  | some .halt => []
  | some _ => [pc + 1]
  | none => []

private theorem successors_eq_instSucc (pc : ℕ) :
    ScanTrace.successors pc = instSucc pc listingProgram[pc]? := by
  unfold ScanTrace.successors instSucc
  cases listingProgram[pc]? with
  | none => rfl
  | some ins => cases ins <;> rfl

private theorem fullSearchBlock_eq : fullSearchBlock = Code.Search.fullCode 318 := by
  unfold fullSearchBlock
  rw [fullSearchAt_eq]

private theorem pivotSearchBlock_eq : pivotSearchBlock = Code.Search.pivotCode 413 512 := by
  unfold pivotSearchBlock
  rw [pivotSearchAt_eq, leafAt_eq]

private theorem leafBlock_eq :
    leafBlock = Code.Leaf.code 512 (returnToParent (413 + Code.Search.pivotStart.length)) := by
  unfold leafBlock
  rw [leafAt_eq, pivotSearchAt_eq]

private theorem fullSearch_succ (i : ℕ) (hi : i < 95) :
    ScanTrace.successors (318 + i) = instSucc (318 + i) (Code.Search.fullCode 318)[i]? := by
  rw [successors_eq_instSucc, ← fullSearchAt_eq,
    fullSearch_placed i (by rw [fullSearchBlock_eq]; exact hi), fullSearchBlock_eq,
    fullSearchAt_eq]

private theorem pivotSearch_succ (i : ℕ) (hi : i < 99) :
    ScanTrace.successors (413 + i) = instSucc (413 + i) (Code.Search.pivotCode 413 512)[i]? := by
  rw [successors_eq_instSucc, ← pivotSearchAt_eq,
    pivotSearch_placed i (by rw [pivotSearchBlock_eq]; exact hi), pivotSearchBlock_eq,
    pivotSearchAt_eq]

private theorem leaf_succ (i : ℕ) (hi : i < 90) :
    ScanTrace.successors (512 + i) =
      instSucc (512 + i)
        (Code.Leaf.code 512 (returnToParent (413 + Code.Search.pivotStart.length)))[i]? := by
  rw [successors_eq_instSucc, ← leafAt_eq,
    leaf_placed i (by rw [leafBlock_eq]; exact hi), leafBlock_eq, leafAt_eq]

/-- Every executed address in a phase before search precedes both scan addresses. -/
private abbrev beforeSearch (a : ℕ) : Prop :=
  a < fullSearchAt ∨ a = fullSearchAt ∨ a = pivotSearchAt

private theorem beforeSearch_closed (a b : ℕ) (hb : b ∈ ScanTrace.successors a) :
    beforeSearch b → beforeSearch a := by
  intro hbb
  by_contra ha
  simp only [beforeSearch, fullSearchAt_eq, pivotSearchAt_eq] at ha hbb
  by_cases h1 : a < 413
  · obtain ⟨i, rfl⟩ : ∃ i, a = 318 + i := ⟨a - 318, by omega⟩
    have hi95 : i < 95 := by omega
    have hi1 : 1 ≤ i := by omega
    rw [fullSearch_succ i hi95] at hb
    exact (show ∀ i : Fin 95, 1 ≤ i.val →
      ∀ b ∈ instSucc (318 + i.val) (Code.Search.fullCode 318)[i.val]?,
        ¬ (b < 318 ∨ b = 318 ∨ b = 413) from by decide) ⟨i, hi95⟩ hi1 b hb hbb
  · by_cases h2 : a < 512
    · obtain ⟨i, rfl⟩ : ∃ i, a = 413 + i := ⟨a - 413, by omega⟩
      have hi99 : i < 99 := by omega
      have hi1 : 1 ≤ i := by omega
      rw [pivotSearch_succ i hi99] at hb
      exact (show ∀ i : Fin 99, 1 ≤ i.val →
        ∀ b ∈ instSucc (413 + i.val) (Code.Search.pivotCode 413 512)[i.val]?,
          ¬ (b < 318 ∨ b = 318 ∨ b = 413) from by decide) ⟨i, hi99⟩ hi1 b hb hbb
    · by_cases h3 : a < 602
      · obtain ⟨i, rfl⟩ : ∃ i, a = 512 + i := ⟨a - 512, by omega⟩
        rw [leaf_succ i (by omega)] at hb
        exact (show ∀ i : Fin 90,
          ∀ b ∈ instSucc (512 + i.val)
            (Code.Leaf.code 512 (returnToParent (413 + Code.Search.pivotStart.length)))[i.val]?,
            ¬ (b < 318 ∨ b = 318 ∨ b = 413) from by decide) ⟨i, by omega⟩ b hb hbb
      · simp [successors_nil a (by rw [listingProgram_length]; omega)] at hb

private theorem ListingSteps.inSetup {I : ℕ → ℤ} {c z : Config} {k : ℕ}
    (h : ListingSteps I c k z) (hz : beforeSearch z.pc) :
    ∀ j ≤ k, beforeSearch (atStep I c j).pc := by
  intro j hj
  by_contra hn
  have ht := h.tail hj
  have hs := ht.stay (safe := fun a => ¬ beforeSearch a) hn
    (fun _ _ h b hb h' => h (beforeSearch_closed _ b hb h'))
  exact (ht.1 ▸ hs (k - j) le_rfl) hz

/-- A full search stays in its block. A pivot search stays in its block or the leaf block. -/
private abbrev activePC {x : Instance} (r : Route x) (a : ℕ) : Prop :=
  match r with
  | .full => fullSearchAt ≤ a ∧ a < pivotSearchAt
  | .pivot _ => pivotSearchAt ≤ a

private theorem active_closed {x : Instance} (r : Route x) (a b : ℕ)
    (ha : activePC r a) (hb : b ∈ ScanTrace.successors a) : activePC r b := by
  cases r with
  | full =>
    simp only [activePC, fullSearchAt_eq, pivotSearchAt_eq] at ha ⊢
    obtain ⟨i, rfl⟩ : ∃ i, a = 318 + i := ⟨a - 318, by omega⟩
    rw [fullSearch_succ i (by omega)] at hb
    exact (show ∀ i : Fin 95,
      ∀ b ∈ instSucc (318 + i.val) (Code.Search.fullCode 318)[i.val]?,
        318 ≤ b ∧ b < 413 from by decide) ⟨i, by omega⟩ b hb
  | pivot P =>
    simp only [activePC, pivotSearchAt_eq] at ha ⊢
    by_cases h1 : a < 512
    · obtain ⟨i, rfl⟩ : ∃ i, a = 413 + i := ⟨a - 413, by omega⟩
      rw [pivotSearch_succ i (by omega)] at hb
      exact (show ∀ i : Fin 99,
        ∀ b ∈ instSucc (413 + i.val) (Code.Search.pivotCode 413 512)[i.val]?,
          413 ≤ b from by decide) ⟨i, by omega⟩ b hb
    · by_cases h2 : a < 602
      · obtain ⟨i, rfl⟩ : ∃ i, a = 512 + i := ⟨a - 512, by omega⟩
        rw [leaf_succ i (by omega)] at hb
        exact (show ∀ i : Fin 90,
          ∀ b ∈ instSucc (512 + i.val)
            (Code.Leaf.code 512 (returnToParent (413 + Code.Search.pivotStart.length)))[i.val]?,
            413 ≤ b from by decide) ⟨i, by omega⟩ b hb
      · simp [successors_nil a (by rw [listingProgram_length]; omega)] at hb

/-- Local scan instructions, including the two boundaries at which a run can end. -/
private abbrev localPC (body a : ℕ) : Prop :=
  (startScan body ≤ a ∧ a ≤ enterChild body) ∨
    (nextTrial body ≤ a ∧ a ≤ returnToParent body)

private theorem local_closed {x : Instance} (r : Route x) (a b : ℕ)
    (ha : localPC r.bodyAt a) (hc : a ≠ enterChild r.bodyAt)
    (hr : a ≠ returnToParent r.bodyAt) (hb : b ∈ ScanTrace.successors a) :
    localPC r.bodyAt b ∧ b ≠ startScan r.bodyAt := by
  cases r with
  | full =>
    dsimp only [Route.bodyAt] at ha hc hr ⊢
    rw [fullSearchAt_eq] at ha hc hr ⊢
    have hrange : 318 ≤ a ∧ a < 413 := by
      simp only [localPC, startScan, enterChild, nextTrial, returnToParent,
        Code.Search.fullStart, List.length] at ha
      omega
    obtain ⟨i, rfl⟩ : ∃ i, a = 318 + i := ⟨a - 318, by omega⟩
    rw [fullSearch_succ i (by omega)] at hb
    exact (show ∀ i : Fin 95,
      ∀ b ∈ instSucc (318 + i.val) (Code.Search.fullCode 318)[i.val]?,
        localPC (318 + Code.Search.fullStart.length) (318 + i.val) →
        318 + i.val ≠ enterChild (318 + Code.Search.fullStart.length) →
        318 + i.val ≠ returnToParent (318 + Code.Search.fullStart.length) →
        localPC (318 + Code.Search.fullStart.length) b ∧
          b ≠ startScan (318 + Code.Search.fullStart.length) from by decide)
      ⟨i, by omega⟩ b hb ha hc hr
  | pivot P =>
    dsimp only [Route.bodyAt] at ha hc hr ⊢
    rw [pivotSearchAt_eq] at ha hc hr ⊢
    have hrange : 413 ≤ a ∧ a < 512 := by
      simp only [localPC, startScan, enterChild, nextTrial, returnToParent,
        Code.Search.pivotStart, List.length] at ha
      omega
    obtain ⟨i, rfl⟩ : ∃ i, a = 413 + i := ⟨a - 413, by omega⟩
    rw [pivotSearch_succ i (by omega)] at hb
    exact (show ∀ i : Fin 99,
      ∀ b ∈ instSucc (413 + i.val) (Code.Search.pivotCode 413 512)[i.val]?,
        localPC (413 + Code.Search.pivotStart.length) (413 + i.val) →
        413 + i.val ≠ enterChild (413 + Code.Search.pivotStart.length) →
        413 + i.val ≠ returnToParent (413 + Code.Search.pivotStart.length) →
        localPC (413 + Code.Search.pivotStart.length) b ∧
          b ≠ startScan (413 + Code.Search.pivotStart.length) from by decide)
      ⟨i, by omega⟩ b hb ha hc hr

private abbrev leafPC {x : Instance} (r : Route x) (a : ℕ) : Prop :=
  visitLeaf r.bodyAt ≤ a ∧ activePC r a

private theorem leaf_closed {x : Instance} (r : Route x) (a b : ℕ)
    (ha : leafPC r a) (hb : b ∈ ScanTrace.successors a) :
    leafPC r b ∨ b = returnToParent r.bodyAt := by
  cases r with
  | full =>
    simp only [leafPC, activePC, Route.bodyAt, fullSearchAt_eq, pivotSearchAt_eq] at ha ⊢
    obtain ⟨i, rfl⟩ : ∃ i, a = 318 + i := ⟨a - 318, by omega⟩
    rw [fullSearch_succ i (by omega)] at hb
    exact (show ∀ i : Fin 95,
      ∀ b ∈ instSucc (318 + i.val) (Code.Search.fullCode 318)[i.val]?,
        visitLeaf (318 + Code.Search.fullStart.length) ≤ 318 + i.val ∧
          318 ≤ 318 + i.val ∧ 318 + i.val < 413 →
        (visitLeaf (318 + Code.Search.fullStart.length) ≤ b ∧ 318 ≤ b ∧ b < 413) ∨
          b = returnToParent (318 + Code.Search.fullStart.length) from by decide)
      ⟨i, by omega⟩ b hb ha
  | pivot P =>
    simp only [leafPC, activePC, Route.bodyAt, pivotSearchAt_eq] at ha ⊢
    by_cases h1 : a < 512
    · obtain ⟨i, rfl⟩ : ∃ i, a = 413 + i := ⟨a - 413, by omega⟩
      rw [pivotSearch_succ i (by omega)] at hb
      exact (show ∀ i : Fin 99,
        ∀ b ∈ instSucc (413 + i.val) (Code.Search.pivotCode 413 512)[i.val]?,
          visitLeaf (413 + Code.Search.pivotStart.length) ≤ 413 + i.val ∧ 413 ≤ 413 + i.val →
          (visitLeaf (413 + Code.Search.pivotStart.length) ≤ b ∧ 413 ≤ b) ∨
            b = returnToParent (413 + Code.Search.pivotStart.length) from by decide)
        ⟨i, by omega⟩ b hb ha
    · by_cases h2 : a < 602
      · obtain ⟨i, rfl⟩ : ∃ i, a = 512 + i := ⟨a - 512, by omega⟩
        rw [leaf_succ i (by omega)] at hb
        exact (show ∀ i : Fin 90,
          ∀ b ∈ instSucc (512 + i.val)
            (Code.Leaf.code 512 (returnToParent (413 + Code.Search.pivotStart.length)))[i.val]?,
            visitLeaf (413 + Code.Search.pivotStart.length) ≤ 512 + i.val ∧ 413 ≤ 512 + i.val →
            (visitLeaf (413 + Code.Search.pivotStart.length) ≤ b ∧ 413 ≤ b) ∨
              b = returnToParent (413 + Code.Search.pivotStart.length) from by decide)
          ⟨i, by omega⟩ b hb ha
      · simp [successors_nil a (by rw [listingProgram_length]; omega)] at hb

private theorem visitLeaf_noScan {x : Instance} {r : Route x} {p : List ℕ}
    {c z : Config} {k : ℕ} (h : ListingSteps x.input c k z)
    (hpc : c.pc = visitLeaf r.bodyAt)
    (hguard : ∀ j < k, BeforeSearchReturn r.bodyAt p.length (atStep x.input c j) ∧
      (atStep x.input c j).mem depth = p.length) :
    ∀ j < k, (atStep x.input c j).pc ≠ startScan r.bodyAt := by
  have hs : leafPC r c.pc := by
    rw [hpc]
    cases r <;> simp only [leafPC, activePC, Route.bodyAt, fullSearchAt_eq, pivotSearchAt_eq] <;>
      decide
  have hi := h.stay (safe := fun a => leafPC r a ∨ a = returnToParent r.bodyAt) (Or.inl hs)
    (fun j hj hq b hb => by
      rcases hq with hq | hq
      · exact leaf_closed r _ b hq hb
      · have hh := hguard j hj
        exact ((hh.1.2 hq).ne hh.2.symm).elim)
  intro j hj he
  rcases hi j hj.le with hq | hq
  · have hl := hq.1
    rw [he] at hl
    simp only [visitLeaf, startScan] at hl
    omega
  · rw [he] at hq
    simp only [startScan, returnToParent] at hq
    omega

private theorem fetch_startScan {x : Instance} (r : Route x) :
    listingProgram[startScan r.bodyAt]? =
      some (.compute .mul targetOffset (reg depth) (reg searchStride)) := by
  cases r with
  | full =>
    have h := fullSearch_placed (i := 43) (by rw [fullSearchBlock_eq]; decide)
    rw [fullSearchBlock_eq] at h
    rw [show startScan (Route.full (x := x)).bodyAt = fullSearchAt + 43 by
      dsimp only [Route.bodyAt, startScan, Code.Search.fullStart, List.length], h]
    rfl
  | pivot P =>
    have h := pivotSearch_placed (i := 46) (by rw [pivotSearchBlock_eq]; decide)
    rw [pivotSearchBlock_eq] at h
    rw [show startScan (Route.pivot P).bodyAt = pivotSearchAt + 46 by
      dsimp only [Route.bodyAt, startScan, Code.Search.pivotStart, List.length], h]
    rfl

private theorem node_noScan {x : Instance} {r : Route x} {c z : Config} {k : ℕ}
    (h : Runs listingProgram x.input (2 ^ r.W - 1) nodeCells c k z) :
    ∀ j < k, (atStep x.input c j).pc ≠ startScan r.bodyAt := by
  induction h with
  | refl => intro j hj; omega
  | cons hf _ hw hs _ ih =>
    intro j hj
    cases j with
    | zero =>
      intro hpc
      rw [Function.iterate_zero_apply] at hpc
      have he := fetch_startScan r
      rw [hpc, he] at hf
      cases hf
      exact (by decide : targetOffset ∉ nodeCells) (hw targetOffset rfl)
    | succ j =>
      rw [Function.iterate_succ_apply, next_of_step hs]
      exact ih j (by omega)

private def blockAvoids (base : ℕ) (blk : Program) (avoid target : ℕ) :
    ℕ → ℕ → Bool → Bool
  | 0, u, marked => !marked || u != target
  | k + 1, u, marked =>
    decide (base ≤ u ∧ u < base + blk.length) &&
      (instSucc u blk[u - base]?).all fun dst =>
        blockAvoids base blk avoid target k dst (marked || u == avoid)

private theorem blockAvoids_sound {base : ℕ} {blk : Program}
    (hplaced : Placed listingProgram base blk) {I : ℕ → ℤ} {c c' : Config}
    {avoid target k u : ℕ} {marked : Bool}
    (hr : ListingSteps I c k c') (hu : c.pc = u) (ht : c'.pc = target)
    (hsafe : blockAvoids base blk avoid target k u marked = true) :
    ¬ (marked = true ∨ ∃ j < k, (atStep I c j).pc = avoid) := by
  induction k generalizing c u marked with
  | zero =>
    rcases hr with ⟨rfl, _⟩
    dsimp only [Function.iterate_zero_apply] at ht
    have hut : u = target := hu.symm.trans ht
    subst hut
    simp only [blockAvoids, bne_self_eq_false, Bool.or_false, Bool.not_eq_true'] at hsafe
    rintro (h | ⟨j, hj, _⟩)
    · rw [hsafe] at h; contradiction
    · omega
  | succ k ih =>
    simp only [blockAvoids, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hsafe
    obtain ⟨⟨hle, hlt⟩, hall⟩ := hsafe
    have he : step listingProgram I c ≠ none := hr.2 0 (by omega)
    obtain ⟨z, hz⟩ := Option.ne_none_iff_exists'.mp he
    have hnext := next_of_step hz
    have hsucc : z.pc ∈ instSucc u blk[u - base]? := by
      have h := ScanTrace.successor_of_step hz
      rw [hu, successors_eq_instSucc] at h
      have hp := hplaced (u - base) (by omega)
      rw [Nat.add_sub_of_le hle] at hp
      rwa [hp] at h
    have hi (j : ℕ) : (atStep I c (j + 1)) = (atStep I z j) := by
      rw [Function.iterate_succ_apply, hnext]
    have hr' : ListingSteps I z k c' := ⟨(hi k).symm.trans hr.1, fun j hj => by
      rw [← hi]; exact hr.2 _ (by omega)⟩
    have hih := ih hr' rfl (hall z.pc hsucc)
    rintro (hm | ⟨j, hj, hq⟩)
    · exact hih (Or.inl (by simp [hm]))
    · cases j with
      | zero =>
        change c.pc = avoid at hq
        have heq : u = avoid := hu.symm.trans hq
        exact hih (Or.inl (by simp [heq]))
      | succ j =>
        exact hih (Or.inr ⟨j, by omega, by simpa only [hi] using hq⟩)

/-- The depth and the bounded digits determine the prefix codes. -/
private theorem ScanEntry.prefix_eq {x : Instance} {r : Route x} {p q : List ℕ} {c : Config}
    (hp : ScanEntry r p c) (hq : ScanEntry r q c) : p = q := by
  obtain ⟨_, ⟨_, _, hlenp, hcodep, _, _, hdp, _, _, _, _, hstackp⟩, _⟩ := hp
  obtain ⟨_, ⟨_, _, _, hcodeq, _, _, hdq, _, _, _, _, hstackq⟩, _⟩ := hq
  have hlen : p.length = q.length := by exact_mod_cast hdp.symm.trans hdq
  apply List.reverse_injective
  apply List.ext_getElem (by simpa only [List.length_reverse] using hlen)
  intro i hi hj
  have hip : i < p.length := by simpa using hi
  have hiq : i < q.length := by simpa using hj
  have hmemP := List.mem_reverse.mp (List.getElem_mem (l := p.reverse) hi)
  have hmemQ := List.mem_reverse.mp (List.getElem_mem (l := q.reverse) hj)
  apply decodeRow_inj (hcodep _ hmemP) (hcodeq _ hmemQ)
  funext j
  have h := (hstackp ⟨i, hip.trans_le hlenp⟩ j hip).symm.trans
    (hstackq ⟨i, hip.trans_le hlenp⟩ j hiq)
  simpa only [decode_row, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj,
    Option.getD_some] using h

/-- Each scan in the segment has a passing prefix in the specified class.
Each prefix has at most one scan entry time in the segment. -/
private def Coverage {x : Instance} (r : Route x) (c : Config) (k : ℕ)
    (scope : ℕ → List ℕ → Prop) : Prop :=
  (∀ j < k, (atStep x.input c j).pc = startScan r.bodyAt →
    ∃ p, scope j p ∧ ScanEntry r p (atStep x.input c j)) ∧
  ∀ p i j, i < k → j < k → ScanEntry r p (atStep x.input c i) →
    ScanEntry r p (atStep x.input c j) → i = j

private theorem Coverage.scope {x : Instance} {r : Route x} {c : Config} {k : ℕ}
    {scope : ℕ → List ℕ → Prop} (h : Coverage r c k scope)
    {j : ℕ} {p : List ℕ} (hj : j < k) (hp : ScanEntry r p (atStep x.input c j)) :
    scope j p := by
  obtain ⟨q, hq, he⟩ := h.1 j hj hp.1
  exact hp.prefix_eq he ▸ hq

private theorem Coverage.widen {x : Instance} {r : Route x} {c : Config} {k : ℕ}
    {s t : ℕ → List ℕ → Prop} (h : Coverage r c k s)
    (sub : ∀ j < k, ∀ p, s j p → ScanEntry r p (atStep x.input c j) → t j p) : Coverage r c k t :=
  ⟨fun j hj hp => let ⟨q, hq, he⟩ := h.1 j hj hp; ⟨q, sub j hj q hq he, he⟩, h.2⟩

private theorem Coverage.none {x : Instance} {r : Route x} {c : Config} {k : ℕ}
    {s : ℕ → List ℕ → Prop} (h : ∀ j < k, (atStep x.input c j).pc ≠ startScan r.bodyAt) :
    Coverage r c k s :=
  ⟨fun j hj he => (h j hj he).elim, fun _ i _ hi _ hentry _ => (h i hi hentry.1).elim⟩

private theorem Coverage.join {x : Instance} {r : Route x} {c a : Config} {k l : ℕ}
    {s t u : ℕ → List ℕ → Prop} (reach : atStep x.input c k = a)
    (h : Coverage r c k s) (h' : Coverage r a l t)
    (left : ∀ j < k, ∀ p, s j p → u j p)
    (right : ∀ j < l, ∀ p, t j p → u (k + j) p)
    (apart : ∀ i < k, ∀ j < l, ∀ p, s i p → t j p → False) :
    Coverage r c (k + l) u := by
  have shift (j : ℕ) : atStep x.input c (k + j) = atStep x.input a j := by
    rw [iterate_shift, reach]
  have later {j : ℕ} (hj : ¬ j < k) : ∃ b, j = k + b := ⟨j - k, by omega⟩
  constructor
  · intro j hj he
    by_cases hk : j < k
    · obtain ⟨p, hp, hq⟩ := h.1 j hk he
      exact ⟨p, left j hk p hp, hq⟩
    · obtain ⟨b, rfl⟩ := later hk
      rw [shift] at he ⊢
      obtain ⟨p, hp, hq⟩ := h'.1 b (by omega) he
      exact ⟨p, right b (by omega) p hp, hq⟩
  · intro p i j hi hj hp hq
    by_cases hki : i < k <;> by_cases hkj : j < k
    · exact h.2 p i j hki hkj hp hq
    · obtain ⟨b, rfl⟩ := later hkj
      rw [shift] at hq
      exact (apart i hki b (by omega) p (h.scope hki hp) (h'.scope (by omega) hq)).elim
    · obtain ⟨b, rfl⟩ := later hki
      rw [shift] at hp
      exact (apart j hkj b (by omega) p (h.scope hkj hq) (h'.scope (by omega) hp)).elim
    · obtain ⟨a, rfl⟩ := later hki
      obtain ⟨b, rfl⟩ := later hkj
      rw [shift] at hp hq
      exact congrArg (k + ·) (h'.2 p a b (by omega) (by omega) hp hq)

private theorem Coverage.silentBefore {x : Instance} {r : Route x} {c a : Config} {k l : ℕ}
    {s : ℕ → List ℕ → Prop} (reach : atStep x.input c k = a) (h : Coverage r a l s)
    (silent : ∀ j < k, (atStep x.input c j).pc ≠ startScan r.bodyAt) :
    Coverage r c (k + l) (fun j p => ∃ i, j = k + i ∧ s i p) :=
  (Coverage.none (s := fun _ _ => False) silent).join reach h
    (fun _ _ _ h => h.elim) (fun i _ _ hi => ⟨i, rfl, hi⟩) (fun _ _ _ _ _ h _ => h)

private theorem Coverage.silentAfter {x : Instance} {r : Route x} {c a : Config} {k l : ℕ}
    {s : ℕ → List ℕ → Prop} (reach : atStep x.input c k = a) (h : Coverage r c k s)
    (silent : ∀ j < l, (atStep x.input a j).pc ≠ startScan r.bodyAt) :
    Coverage r c (k + l) s :=
  h.join reach (Coverage.none (s := fun _ _ => False) silent)
    (fun _ _ _ h => h) (fun _ _ _ h => h.elim) (fun _ _ _ _ _ _ h => h)

private def ChildSuffix {x : Instance} (r : Route x) (p : List ℕ)
    (rows : List (Fin x.n → ℤ)) (q : List ℕ) : Prop :=
  ∃ w, decodeRow r.E x.n w ∈ rows ∧ (w :: p).IsSuffix q

private theorem childSuffix_disjoint {x : Instance} {r : Route x} {p q : List ℕ}
    {u v : List (Fin x.n → ℤ)} (hs : ∀ row ∈ u, row ∉ v)
    (hu : ChildSuffix r p u q) (hv : ChildSuffix r p v q) : False := by
  obtain ⟨a, ha, ha'⟩ := hu
  obtain ⟨b, hb, hb'⟩ := hv
  have h : a :: p = b :: p :=
    (List.suffix_of_suffix_length_le ha' hb' (by simp)).eq_of_length rfl
  injection h with eq
  subst b
  exact hs _ ha hb

private theorem childSuffix_ne {x : Instance} {r : Route x} {p q : List ℕ}
    {rows : List (Fin x.n → ℤ)} (h : ChildSuffix r p rows q) : q ≠ p := by
  obtain ⟨w, _, h⟩ := h
  have hh := h.length_le
  simp only [List.length_cons] at hh
  intro he
  rw [he] at hh
  omega

private def TraceScope {x : Instance} (r : Route x) (p : List ℕ)
    (rows : List (Fin x.n → ℤ)) (j : ℕ) (q : List ℕ) : Prop :=
  (j = 0 ∧ q = p) ∨ ChildSuffix r p rows q

private theorem trace_coverage {x : Instance} {r : Route x} {p : List ℕ}
    {c z : Config} {k : ℕ} {rows : List (Fin x.n → ℤ)}
    (h : ListingScanTrace x.input r.bodyAt x.n (r.stack + 2 * (p.length * x.n))
      p.length (ScanTrace.ChildEntry r p) c k rows z)
    (children : ∀ w a e m, a.pc = testNode r.bodyAt → SearchState r (w :: p) a →
      NewRow r p w → ListingSteps x.input a m e → e.pc = returnToParent r.bodyAt →
      e.mem depth = p.length + 1 →
      (∀ j < m, BeforeSearchReturn r.bodyAt (p.length + 1) (atStep x.input a j)) →
      Coverage r a m (fun _ q => (w :: p).IsSuffix q))
    (hlocal : localPC r.bodyAt c.pc) (hentry : c.pc = startScan r.bodyAt → ScanEntry r p c)
    (hnodup : rows.Nodup) :
    (localPC r.bodyAt z.pc ∧ (0 < k → z.pc ≠ startScan r.bodyAt)) ∧
      Coverage r c k (TraceScope r p rows) := by
  induction h with
  | @localRun c z k run edges _ =>
    have hall := run.stay (safe := fun a => localPC r.bodyAt a) hlocal
      (fun j hj hp b hb => (local_closed r _ b hp (edges j hj).1 (edges j hj).2 hb).1)
    have notAgain {j : ℕ} (hj : j < k) :=
      (local_closed r _ _ (hall j hj.le) (edges j hj).1 (edges j hj).2 (run.advance hj)).2
    have first {j : ℕ} (hj : j ≤ k) (he : (atStep x.input c j).pc = startScan r.bodyAt) :
        j = 0 := by
      cases j with
      | zero => rfl
      | succ j => exact (notAgain (by omega) he).elim
    refine ⟨⟨run.1 ▸ hall k le_rfl, fun hk he => ?_⟩, ?_, ?_⟩
    · exact (Nat.ne_of_gt hk) (first le_rfl (by rwa [run.1]))
    · intro j hj he
      have hj0 := first hj.le he
      subst j
      exact ⟨p, Or.inl ⟨rfl, rfl⟩, hentry he⟩
    · intro q i j hi hj hp hq
      exact (first hi.le hp.1).trans (first hj.le hq.1).symm
  | @child c a e z m l hc _ push _ ha _ he body before hend hdepth pop _ hl _ hpop =>
    obtain ⟨w, hw, hstate, hnew⟩ := he
    have inner := children w a e m ha hstate hnew body hend hdepth before
    have pre : ∀ j < 4, (atStep x.input c j).pc ≠ startScan r.bodyAt := by
      intro j hj hp
      exact ScanTrace.bodyAvoids_sound (r := r) (m₁ := 41) (m₂ := 41) (target := 7) (u := 58)
        (marked := false) push hc ha (by decide) (Or.inr ⟨j, hj, Or.inl hp⟩)
    have post : ∀ j < l, (atStep x.input e j).pc ≠ startScan r.bodyAt := by
      intro j hj hp
      split at hpop
      · exact ScanTrace.bodyAvoids_sound (r := r) (m₁ := 41) (m₂ := 41) (target := 71) (u := 71)
          (marked := false) pop hend hpop
          ((show ∀ i : Fin 7, ScanTrace.bodyAvoids 41 41 71 i 71 false = true from by decide)
            ⟨l, by omega⟩) (Or.inr ⟨j, hj, Or.inl hp⟩)
      · exact ScanTrace.bodyAvoids_sound (r := r) (m₁ := 41) (m₂ := 41) (target := 62) (u := 71)
          (marked := false) pop hend hpop
          ((show ∀ i : Fin 7, ScanTrace.bodyAvoids 41 41 62 i 71 false = true from by decide)
            ⟨l, by omega⟩) (Or.inr ⟨j, hj, Or.inl hp⟩)
    have mid := inner.silentBefore push.1 pre
    have all := mid.silentAfter (push.trans body).1 post
    refine ⟨⟨?_, fun _ => ?_⟩, all.widen ?_⟩
    · rw [hpop]
      unfold localPC
      simp only [nextTrial, returnToParent]
      split
      · exact Or.inr ⟨by omega, le_rfl⟩
      · exact Or.inr ⟨le_rfl, by omega⟩
    · rw [hpop]
      split <;> simp [returnToParent, nextTrial, startScan]
    · intro j _ q hq _
      obtain ⟨_, _, hq⟩ := hq
      exact Or.inr ⟨w, List.mem_singleton.mpr hw.symm, hq⟩
  | @append c a z k l u v h₁ h₂ ih₁ ih₂ =>
    obtain ⟨hu, hv, hsep⟩ := List.nodup_append.mp hnodup
    obtain ⟨⟨hla, hpa⟩, cover₁⟩ := ih₁ hlocal hentry hu
    obtain ⟨⟨hlz, hpz⟩, cover₂⟩ := ih₂ hla (fun he => by
      by_cases hk : k = 0
      · have same : c = a := by simpa [hk] using h₁.steps.1
        subst a
        exact hentry he
      · exact (hpa (Nat.pos_of_ne_zero hk) he).elim) hv
    have cover₂' := cover₂.widen
      (t := fun j q => TraceScope r p v j q ∧ (q = p → k = 0)) (fun j _ q hq he =>
        ⟨hq, fun hqp => by
          rcases hq with ⟨rfl, _⟩ | hs
          · by_contra hk
            exact hpa (Nat.pos_of_ne_zero hk) he.1
          · exact (childSuffix_ne hs hqp).elim⟩)
    have step₁ : ListingSteps x.input c k a := h₁.steps
    refine ⟨⟨hlz, fun hpos => ?_⟩, cover₁.join step₁.1 cover₂' ?_ ?_ ?_⟩
    · by_cases hl : 0 < l
      · exact hpz hl
      · have step₂ : ListingSteps x.input a l z := h₂.steps
        have hsame : a = z := by simpa [show l = 0 by omega] using step₂.1
        exact hsame ▸ hpa (by omega)
    · intro j _ q hq
      rcases hq with hq | ⟨w, hw, hs⟩
      · exact Or.inl hq
      · exact Or.inr ⟨w, List.mem_append_left _ hw, hs⟩
    · intro j _ q ⟨hq, hzero⟩
      rcases hq with ⟨hj0, hq⟩ | ⟨w, hw, hs⟩
      · exact Or.inl ⟨by have := hzero hq; omega, hq⟩
      · exact Or.inr ⟨w, List.mem_append_right _ hw, hs⟩
    · intro i hi j hj q hq ⟨hs, hzero⟩
      rcases hq with ⟨hi0, rfl⟩ | hq
      · exact (Nat.ne_of_gt (Nat.zero_le i |>.trans_lt hi)) (hzero rfl)
      · rcases hs with ⟨_, rfl⟩ | hs
        · exact childSuffix_ne hq rfl
        · exact childSuffix_disjoint (fun a ha hb => hsep a ha a hb rfl) hq hs

private def FirstReturn {x : Instance} (r : Route x) (p : List ℕ) (c : Config) (k : ℕ)
    (z : Config) : Prop :=
  ListingSteps x.input c k z ∧ z.pc = returnToParent r.bodyAt ∧ z.mem depth = p.length ∧
    ∀ j < k, BeforeSearchReturn r.bodyAt p.length (atStep x.input c j)

private theorem FirstReturn.unique {x : Instance} {r : Route x} {p : List ℕ} {c a b : Config}
    {k l : ℕ} (h : FirstReturn r p c k a) (h' : FirstReturn r p c l b) : k = l := by
  have not_lt {k l : ℕ} {a b : Config}
      (h : FirstReturn r p c k a) (h' : FirstReturn r p c l b) : ¬ k < l := by
    intro hk
    have ha := h'.2.2.2 k hk
    rw [h.1.1] at ha
    exact (ha.2 h.2.1).ne h.2.2.1.symm
  exact le_antisymm (Nat.le_of_not_gt (not_lt h' h)) (Nat.le_of_not_gt (not_lt h h'))

private theorem FirstReturn.prepend {x : Instance} {r : Route x} {p : List ℕ} {c a b : Config}
    {k l : ℕ} (h : ListingSteps x.input c k a)
    (hg : ∀ j < k, BeforeSearchReturn r.bodyAt p.length (atStep x.input c j))
    (h' : FirstReturn r p a l b) : FirstReturn r p c (k + l) b := by
  refine ⟨h.trans h'.1, h'.2.1, h'.2.2.1, ?_⟩
  intro j hj
  by_cases hk : j < k
  · exact hg j hk
  · obtain ⟨i, rfl⟩ : ∃ i, j = k + i := ⟨j - k, by omega⟩
    rw [iterate_shift, h.1]
    exact h'.2.2.2 i (by omega)

private theorem leaf_segment {x : Instance} {r : Route x} {p : List ℕ} {c : Config}
    (hpc : c.pc = visitLeaf r.bodyAt) (hf : SearchState r p c)
    (hlen : p.length = r.rows) (hpass : prefixTestPasses r.E x.n x.D r.gram p = true) :
    ∃ k z, FirstReturn r p c k z ∧ SearchState r p z ∧
      ∀ j < k, (atStep x.input c j).pc ≠ startScan r.bodyAt := by
  obtain ⟨k, z, hr, _, hpost, hg⟩ :=
    visitLeaf_run leaf_check_contract output_contract hpc hf hlen hpass
  exact ⟨k, z, ⟨hr.listingSteps, hpost.1, hpost.2.1.2.2.2.2.2.2.1, fun j hj => (hg j hj).1⟩,
    hpost.2.1, visitLeaf_noScan hr.listingSteps hpc hg⟩

private theorem scan_coverage {x : Instance} (r : Route x) (d : ℕ) (p : List ℕ) (c : Config)
    (hd : p.length + (d + 1) = r.rows) (h : ScanEntry r p c) :
    ∃ k z, FirstReturn r p c k z ∧ SearchState r p z ∧
      Coverage r c k (fun _ q => p.IsSuffix q) := by
  induction d generalizing p c with
  | zero => exact run 0 p c hd h (fun e he => by omega)
  | succ d ih => exact run (d + 1) p c hd h (fun e he => by
      have eq : d = e := by omega
      subst e
      exact ih)
where
  run (d : ℕ) (p : List ℕ) (c : Config) (hd : p.length + (d + 1) = r.rows)
      (h : ScanEntry r p c)
      (deeper : ∀ e, d = e + 1 → ∀ (q : List ℕ) (a : Config),
        q.length + (e + 1) = r.rows → ScanEntry r q a →
        ∃ m z, FirstReturn r q a m z ∧ SearchState r q z ∧
          Coverage r a m (fun _ u => q.IsSuffix u)) :
      ∃ k z, FirstReturn r p c k z ∧ SearchState r p z ∧
        Coverage r c k (fun _ q => p.IsSuffix q) := by
    obtain ⟨k, rows, z, trace, steps, guard, _, nodup, _, hret, hf, _⟩ :=
      listing_row_scan x r p c h.1 h.2.1 h.2.2.1 h.2.2.2
    have covered := trace_coverage trace ?_
      (by rw [h.1]; exact Or.inl ⟨le_rfl, by simp [startScan, enterChild]⟩)
      (fun _ => h) nodup
    · refine ⟨k, z, ⟨steps, hret, hf.2.2.2.2.2.2.1, guard⟩, hf, covered.2.widen ?_⟩
      intro j hj q hq he
      rcases hq with ⟨_, rfl⟩ | ⟨w, _, hs⟩
      · exact List.suffix_rfl
      · exact (List.suffix_cons w p).trans hs
    · intro w a b m hpc ha hw body hend hdepth before
      let q := w :: p
      have hlen : q.length + d = r.rows := by simp only [q, List.length_cons]; omega
      have actual : FirstReturn r q a m b :=
        ⟨body, hend, by simpa [q] using hdepth, by simpa [q] using before⟩
      obtain ⟨l, u, hn, _, hcu, _, hpu⟩ := node_run r p w a hpc ha hw
      have silent := node_noScan hn
      have hu : SearchState r q u :=
        node_keeps (fun _ => node_keep (hn.iterate ▸ hn.agrees l le_rfl)) hcu ha
      have prefixGuard : ∀ j < l, BeforeSearchReturn r.bodyAt q.length (atStep x.input a j) := by
        apply guard_of_fixed_depth (hn.within (size := x.size) le_rfl)
        · intro j hj
          exact (node_keep (hn.agrees j hj) (by decide : depth < 37 ∨ 48 ≤ depth)).trans
            ha.2.2.2.2.2.2.1
        · rw [hpu]
          split <;> (try split) <;> simp [visitLeaf, startScan, returnToParent, Code.Search.halt]
      by_cases pass : prefixTestPasses r.E x.n x.D r.gram q = true
      · cases d with
        | zero =>
          have ht : q.length = r.rows := by omega
          have hpc' : u.pc = visitLeaf r.bodyAt := by
            have eq : p.length + 1 = r.rows := ht
            have pass' : prefixTestPasses r.E x.n x.D r.gram (w :: p) = true := pass
            simpa only [ite_eq_left pass', ite_eq_left eq] using hpu
          obtain ⟨n, v, hv, _, hsilent⟩ := leaf_segment hpc' hu ht pass
          have eq := actual.unique
            (hv.prepend (show ListingSteps x.input a l u from ⟨hn.iterate, hn.defined⟩) prefixGuard)
          rw [eq]
          exact (Coverage.none (s := fun _ _ => False) hsilent |>.silentBefore hn.iterate silent)
            |>.widen (by
            intro j hj s hs _
            obtain ⟨_, _, h⟩ := hs
            exact h.elim)
        | succ e =>
          have lt : q.length < r.rows := by omega
          have hpc' : u.pc = startScan r.bodyAt := by
            have ne : p.length + 1 ≠ r.rows := Nat.ne_of_lt lt
            have pass' : prefixTestPasses r.E x.n x.D r.gram (w :: p) = true := pass
            simpa only [ite_eq_left pass', ite_eq_right ne] using hpu
          obtain ⟨n, v, hv, _, hc⟩ := deeper e rfl q u hlen ⟨hpc', hu, pass, lt⟩
          have eq := actual.unique
            (hv.prepend (show ListingSteps x.input a l u from ⟨hn.iterate, hn.defined⟩) prefixGuard)
          rw [eq]
          exact (hc.silentBefore hn.iterate silent).widen (by
            rintro j hj s ⟨i, hi, hs⟩ _
            exact hs)
      · have hpc' : u.pc = returnToParent r.bodyAt := by simpa [q, pass] using hpu
        have nodeReturn : FirstReturn r q a l u :=
          ⟨⟨hn.iterate, hn.defined⟩, hpc', hu.2.2.2.2.2.2.1, prefixGuard⟩
        rw [actual.unique nodeReturn]
        exact Coverage.none silent

private theorem search_from_ready {x : Instance} {r : Route x} {c : Config}
    (hp : c.pc = r.searchAt) (hready : r.readyToSearch c) (hcur : c.current = []) :
    ∃ k z, ListingSteps x.input c k z ∧ listingProgram[z.pc]? = some .halt ∧ z.current = [] ∧
      Coverage r c k (fun _ _ => True) := by
  obtain ⟨k, a, init, hk, regs, cur, _, ha⟩ := root_start_wp hp hready
  have ready := root_start_state hready hcur regs cur (init.iterate ▸ init.agrees k le_rfl)
  have hpass := root_pass hready
  have before : ∀ j < k, (atStep x.input c j).pc ≠ startScan r.bodyAt := by
    intro j hj hpc
    cases r with
    | full =>
      have hpl : Placed listingProgram 318 (Code.Search.fullCode 318) := by
        rw [← fullSearchBlock_eq, ← fullSearchAt_eq]; exact fullSearch_placed
      simp only [Route.searchAt, Route.bodyAt, fullSearchAt_eq, startScan, visitLeaf,
        Code.Search.fullStart, List.length] at hp ha hpc
      change ((next listingProgram x.input)^[j] c).pc = 361 at hpc
      split at ha
      · change a.pc = 398 at ha
        exact blockAvoids_sound hpl ⟨init.iterate, init.defined⟩ hp ha
          ((show ∀ i : Fin 13, blockAvoids 318 (Code.Search.fullCode 318) 361 398 i 318 false = true
              from by decide) ⟨k, by omega⟩) (Or.inr ⟨j, hj, hpc⟩)
      · change a.pc = 361 at ha
        exact blockAvoids_sound hpl ⟨init.iterate, init.defined⟩ hp ha
          ((show ∀ i : Fin 13, blockAvoids 318 (Code.Search.fullCode 318) 361 361 i 318 false = true
              from by decide) ⟨k, by omega⟩) (Or.inr ⟨j, hj, hpc⟩)
    | pivot P =>
      have hpl : Placed listingProgram 413 (Code.Search.pivotCode 413 512) := by
        rw [← pivotSearchBlock_eq, ← pivotSearchAt_eq]; exact pivotSearch_placed
      simp only [Route.searchAt, Route.bodyAt, pivotSearchAt_eq, startScan, visitLeaf,
        Code.Search.pivotStart, List.length] at hp ha hpc
      change ((next listingProgram x.input)^[j] c).pc = 459 at hpc
      split at ha
      · change a.pc = 496 at ha
        exact blockAvoids_sound hpl ⟨init.iterate, init.defined⟩ hp ha
          ((show ∀ i : Fin 13,
              blockAvoids 413 (Code.Search.pivotCode 413 512) 459 496 i 413 false = true
              from by decide) ⟨k, by omega⟩) (Or.inr ⟨j, hj, hpc⟩)
      · change a.pc = 459 at ha
        exact blockAvoids_sound hpl ⟨init.iterate, init.defined⟩ hp ha
          ((show ∀ i : Fin 13,
              blockAvoids 413 (Code.Search.pivotCode 413 512) 459 459 i 413 false = true
              from by decide) ⟨k, by omega⟩) (Or.inr ⟨j, hj, hpc⟩)
  have body : ∃ m b, FirstReturn r [] a m b ∧ SearchState r [] b ∧
      Coverage r a m (fun _ _ => True) := by
    cases hm : r.rows with
    | zero =>
      rw [hm, ite_eq_left rfl] at ha
      obtain ⟨m, b, ret, state, silent⟩ := leaf_segment ha ready (by simpa using hm.symm) hpass
      exact ⟨m, b, ret, state, Coverage.none silent⟩
    | succ d =>
      rw [hm, ite_eq_right (Nat.succ_ne_zero _)] at ha
      have hl : ([] : List ℕ).length < r.rows := by simp [hm]
      obtain ⟨m, b, ret, state, cover⟩ := scan_coverage r d [] a (by simpa using hm.symm)
        ⟨ha, ready, hpass, hl⟩
      exact ⟨m, b, ret, state, cover.widen (fun _ _ _ _ _ => trivial)⟩
  obtain ⟨m, b, ret, state, cover⟩ := body
  obtain ⟨l, z, last, hl, halt, current, _⟩ := root_return_wp ret.2.1 state
  have silent : ∀ j < l, (atStep x.input b j).pc ≠ startScan r.bodyAt := by
    intro j hj
    have hzero : j = 0 := by omega
    rw [hzero, Function.iterate_zero_apply, ret.2.1]
    simp [returnToParent, startScan]
  have head : ListingSteps x.input c k a := ⟨init.iterate, init.defined⟩
  have mid := head.trans ret.1
  exact ⟨k + m + l, z, mid.trans ⟨last.iterate, last.defined⟩, halt, current,
    ((cover.silentBefore head.1 before).silentAfter mid.1 silent).widen (fun _ _ _ _ _ => trivial)⟩

private theorem beforeSearch_noScanPC {c : Config} (h : beforeSearch c.pc) : ¬ IsScanPC c := by
  rintro (hf | hp)
  · rw [hf] at h
    simp only [beforeSearch, startScan, fullSearchAt_eq, pivotSearchAt_eq,
      Code.Search.fullStart, List.length] at h
    omega
  · rw [hp] at h
    simp only [beforeSearch, startScan, fullSearchAt_eq, pivotSearchAt_eq,
      Code.Search.pivotStart, List.length] at h
    omega

private theorem scanPC_of_entry {x : Instance} {r : Route x} {p : List ℕ} {c : Config}
    (h : ScanEntry r p c) : IsScanPC c := by
  cases r
  · exact Or.inl h.1
  · exact Or.inr h.1

private theorem scan_not_halt {x : Instance} (r : Route x) :
    listingProgram[startScan r.bodyAt]? ≠ some .halt := by
  rw [fetch_startScan r]
  intro h
  cases h

private theorem active_scan {x : Instance} {r : Route x} {c : Config}
    (h : activePC r c.pc) (hc : IsScanPC c) : c.pc = startScan r.bodyAt := by
  cases r with
  | full =>
    rcases hc with he | he
    · exact he
    · rw [he] at h
      simp only [activePC, startScan, fullSearchAt_eq, pivotSearchAt_eq,
        Code.Search.pivotStart, List.length] at h
      omega
  | pivot P =>
    rcases hc with he | he
    · rw [he] at h
      simp only [activePC, startScan, fullSearchAt_eq, pivotSearchAt_eq,
        Code.Search.fullStart, List.length] at h
      omega
    · exact he

private theorem initialized_ready {x : Instance} (hd : nonnegative x.G = true) :
    let r := initializedRoute x
    ∃ k a, ListingSteps x.input Config.init k a ∧
      a.pc = r.searchAt ∧ r.readyToSearch a ∧ a.current = [] := by
  obtain ⟨_, _, a, c, h, hp, hs, hc, _⟩ := firstSetup_contract x
  rw [ite_eq_left hd] at hp
  obtain ⟨b, u, hu, hsu, hcu, _, he⟩ := elimination_run elimination_contracts x c hp hs
    (h.reach ▸ h.space_le a le_rfl)
  have init := h.listingSteps.trans hu.listingSteps
  unfold initializedRoute
  cases hplan : x.elimination.plan with
  | none =>
    rw [hplan] at he
    obtain ⟨m, v, hv, hpv, hvready, hcv, _⟩ :=
      secondSetup_contract x .full u he ⟨hd, hsu, trivial⟩ (hu.reach ▸ hu.space_le b le_rfl)
    exact ⟨a + b + m, v, init.trans hv.listingSteps, hpv, hvready, (hcv.trans hcu).trans hc⟩
  | some P =>
    rw [hplan] at he
    obtain ⟨m, v, hv, hpv, hsv, hPv, hGv, hcv, _⟩ :=
      pivotCopy_contract x P u he.1 (Elimination.certifiedPlan_sound hplan) hsu he.2
        (hu.reach ▸ hu.space_le b le_rfl)
    obtain ⟨l, w, hw, hpw, hwready, hcw, _⟩ :=
      secondSetup_contract x (.pivot P) v hpv ⟨hd, hsv, hplan, hPv, hGv⟩
        (hv.reach ▸ hv.space_le m le_rfl)
    exact ⟨a + b + m + l, w, (init.trans hv.listingSteps).trans hw.listingSteps,
      hpw, hwready, ((hcw.trans hcv).trans hcu).trans hc⟩

/-- Every scan entry of the initialized program has a unique passing prefix. Each passing
prefix of the active Gram matrix with valid row codes and fewer than the active number of
rows has a unique scan entry. Its trace gives the visit order and restores the caller's
stack. A negative diagonal gives no scan. -/
theorem listing_initialized_row_scans (x : Instance) :
    ∃ k, HaltsAt listingProgram x.input k ∧
      if nonnegative x.G then InitializedRowScans (initializedRoute x) k
      else ∀ j < k, ¬ IsScanPC (configAt listingProgram x.input j) := by
  by_cases hd : nonnegative x.G = true
  · simp only [hd, ↓reduceIte]
    let r := initializedRoute x
    obtain ⟨k, a, init, hp, hready, hcur⟩ := initialized_ready hd
    change a.pc = r.searchAt at hp
    change r.readyToSearch a at hready
    obtain ⟨m, z, body, halt, current, cover⟩ := search_from_ready hp hready hcur
    have all := init.trans body
    have pre : beforeSearch a.pc := by
      rw [hp]
      cases r <;> simp only [beforeSearch, Route.searchAt, fullSearchAt_eq, pivotSearchAt_eq] <;>
        decide
    have none {j : ℕ} (hj : j ≤ k) : ¬ IsScanPC (configAt listingProgram x.input j) :=
      beforeSearch_noScanPC (init.inSetup pre j hj)
    have active := body.stay (safe := activePC r)
      (by rw [hp]; cases r <;>
        simp only [activePC, Route.searchAt, fullSearchAt_eq, pivotSearchAt_eq] <;> decide)
      (fun _ _ h b hb => active_closed r _ b h hb)
    have shift (j : ℕ) : configAt listingProgram x.input (k + j) = atStep x.input a j := by
      unfold configAt
      rw [iterate_shift, init.1]
    have reaches : configAt listingProgram x.input (k + m) = z := all.1
    refine ⟨k + m, ⟨all.2, reaches.symm ▸ halt, reaches.symm ▸ current⟩, ?_, ?_⟩
    · intro j hj hpc
      have hge : k ≤ j := by
        by_contra h
        exact none (by omega) hpc
      obtain ⟨i, rfl⟩ : ∃ i, j = k + i := ⟨j-k, by omega⟩
      rw [shift] at hpc ⊢
      obtain ⟨p, _, he⟩ := cover.1 i (by omega) (active_scan (active i (by omega)) hpc)
      refine ⟨p, ⟨he, listing_row_scan x r p _ he.1 he.2.1 he.2.2.1⟩, ?_⟩
      exact fun q hq => hq.1.prefix_eq he
    · intro p hlt codes pass
      obtain ⟨j, b, run, state, hpc⟩ := passing_prefix_reached hp hready hcur p codes pass
      rw [ite_eq_right (Nat.ne_of_lt hlt)] at hpc
      have hj : j < m := by
        by_contra! hn
        rcases hn.eq_or_lt with h | h
        · have hsame : z = b := by rw [← body.1, h, run.1]
          have hf : listingProgram[b.pc]? = some .halt := hsame ▸ halt
          rw [hpc] at hf
          exact scan_not_halt r hf
        · have no := step_halt (I := x.input) (c := z) halt
          exact run.2 m h (body.1.symm ▸ no)
      refine ⟨k + j, ⟨by omega, ?_⟩, ?_⟩
      · rw [shift, run.1]
        exact ⟨hpc, state, pass, hlt⟩
      · intro i ⟨hi, he⟩
        have his := scanPC_of_entry he
        have hki : k ≤ i := by by_contra h; exact none (by omega) his
        obtain ⟨l, rfl⟩ : ∃ l, i = k + l := ⟨i-k, by omega⟩
        rw [shift] at he
        exact congrArg (k + ·)
          (cover.2 p l j (by omega) hj he (run.1.symm ▸ ⟨hpc, state, pass, hlt⟩))
  · simp only [hd]
    obtain ⟨_, _, k, z, run, hp, _, hc, _⟩ := firstSetup_contract x
    rw [ite_eq_right hd] at hp
    have pre : beforeSearch z.pc := by
      rw [hp]
      simp only [beforeSearch, fullSearchAt_eq, pivotSearchAt_eq, Code.FirstSetup.halt,
        firstSetupAt]
      decide
    have h := run.listingSteps
    have reaches : configAt listingProgram x.input k = z := h.1
    exact ⟨k, ⟨h.2, reaches.symm ▸ (hp.symm ▸ firstSetup_halt), reaches.symm ▸ hc⟩,
      fun j hj => beforeSearch_noScanPC (h.inSetup pre j hj.le)⟩

end HadamardCount.Listing.Machine
