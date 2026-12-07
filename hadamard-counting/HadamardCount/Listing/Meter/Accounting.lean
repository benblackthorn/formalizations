/-
Copyright (c) 2026 Benedek Blackthorn. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benedek Blackthorn
-/
module

public import HadamardCount.Listing.Meter.Work

/-!
# The metered depth-first search

`meteredSearch` runs the depth-first search of `search` and records, beside the output
state, the sum of the charges of every visited node, rejected nodes included, and the peak
space: the stack frame of a node plus the largest peak among its children. The output state
is not counted in space. `meteredSearch_output`, `meteredSearch_work` and
`meteredSearch_peak` identify the three fields with `search`, `work` and `peak`.
If each accepted leaf costs at least one unit, `leaves_length_le_work` bounds the number
of accepted leaves by the work.
-/

public section



namespace HadamardCount.Listing

/-- Result of a metered depth-first search: final output state, total work, and peak space. -/
structure MeteredSearch (σ : Type) where
  /-- Final output state produced by the search. -/
  outputState : σ
  /-- Total work charged across all visited nodes, including rejected ones. -/
  spent : ℕ
  /-- Peak stack space used during the search, excluding the output state. -/
  high : ℕ

/-- Run one child search from the current output state, add its work, and keep the larger of
its peak space and the peak so far. -/
@[expose] def addChild {σ : Type} (child : ℕ → σ → MeteredSearch σ)
    (i : ℕ) (a : MeteredSearch σ) : MeteredSearch σ :=
  let z := child i a.outputState
  ⟨z.outputState, z.spent + a.spent, max z.high a.high⟩

/-- Run the depth-first search from prefix `p` and state `s`, recording output state, total
work, and peak stack space. -/
@[expose] def meteredSearch {σ : Type} (q : ℕ) (ok : List ℕ → Bool)
    (emit : List ℕ → σ → σ) (charge stackFrame : List ℕ → ℕ) :
    ℕ → List ℕ → σ → MeteredSearch σ
  | 0, p, s => ⟨if ok p then emit p s else s, charge p, stackFrame p⟩
  | d+1, p, s =>
    if ok p then
      let z := scan (addChild (fun i t => meteredSearch q ok emit charge stackFrame d (i::p) t))
        q ⟨s, charge p, 0⟩
      ⟨z.outputState,z.spent,stackFrame p+z.high⟩
    else ⟨s,charge p,stackFrame p⟩

private theorem scan_proj {α β : Type} (f : α → β)
    (l : ℕ → α → α) (r : ℕ → β → β) (h : ∀ i a, f (l i a) = r i (f a)) :
    ∀ k a, f (scan l k a) = scan r k (f a) := by
  intro k
  induction k with
  | zero => intro a; rfl
  | succ k ih => intro a; rw [scan, scan, ih, h]

private theorem scan_max (f : ℕ → ℕ) (k x : ℕ) :
    scan (fun i a => max (f i) a) k x = max ((Finset.range k).sup f) x := by
  induction k generalizing x with
  | zero => simp [scan]
  | succ k ih =>
    rw [scan,ih,Finset.range_add_one,Finset.sup_insert]
    exact max_left_comm _ _ _ |>.trans (max_assoc _ _ _).symm

private theorem metered_spec {σ : Type} (q : ℕ) (ok : List ℕ → Bool)
    (emit : List ℕ → σ → σ) (c f : List ℕ → ℕ) (d : ℕ) :
    ∀ p s, let z := meteredSearch q ok emit c f d p s
      z.outputState = search q ok emit d p s ∧
        z.spent = work q ok c d p ∧ z.high = peak q ok f d p := by
  induction d with
  | zero => intro p s; exact ⟨rfl,rfl,rfl⟩
  | succ d ih =>
    intro p s
    by_cases hp : ok p = true
    · simp only [meteredSearch,search,work,peak,hp,ite_true]
      let a : MeteredSearch σ := ⟨s,c p,0⟩
      let L := addChild (fun i t => meteredSearch q ok emit c f d (i::p) t)
      have hs : (scan L q a).outputState = scan (fun i t => search q ok emit d (i::p) t) q s :=
        scan_proj MeteredSearch.outputState L _ (fun i t => (ih (i::p) t.outputState).1) q a
      have hn : (scan L q a).spent = scan (fun i t => work q ok c d (i::p)+t) q (c p) := by
        apply scan_proj MeteredSearch.spent L _
        intro i t
        exact congrArg (· + t.spent) (ih (i::p) t.outputState).2.1
      have hm : (scan L q a).high = scan (fun i t => max (peak q ok f d (i::p)) t) q 0 := by
        apply scan_proj MeteredSearch.high L _
        intro i t
        exact congrArg (fun n => max n t.high) (ih (i::p) t.outputState).2.2
      refine ⟨hs,hn,?_⟩
      change f p + (scan L q a).high = _
      rw [hm,scan_max,Nat.max_zero]
    · simp [meteredSearch,search,work,peak,hp]

theorem meteredSearch_output {σ : Type} (q : ℕ) (ok : List ℕ → Bool)
    (emit : List ℕ → σ → σ) (charge stackFrame : List ℕ → ℕ) (d : ℕ)
      (p : List ℕ) (s : σ) :
    (meteredSearch q ok emit charge stackFrame d p s).outputState = search q ok emit d p s :=
  (metered_spec q ok emit charge stackFrame d p s).1

theorem meteredSearch_work {σ : Type} (q : ℕ) (ok : List ℕ → Bool)
    (emit : List ℕ → σ → σ) (charge stackFrame : List ℕ → ℕ) (d : ℕ)
      (p : List ℕ) (s : σ) :
    (meteredSearch q ok emit charge stackFrame d p s).spent = work q ok charge d p :=
  (metered_spec q ok emit charge stackFrame d p s).2.1

theorem meteredSearch_peak {σ : Type} (q : ℕ) (ok : List ℕ → Bool)
    (emit : List ℕ → σ → σ) (charge stackFrame : List ℕ → ℕ) (d : ℕ)
      (p : List ℕ) (s : σ) :
    (meteredSearch q ok emit charge stackFrame d p s).high = peak q ok stackFrame d p :=
  (metered_spec q ok emit charge stackFrame d p s).2.2

/-- If every accepted leaf is charged at least one, the number of accepted leaves is at most
the work. -/
theorem leaves_length_le_work (q : ℕ) (ok : List ℕ → Bool) (charge : List ℕ → ℕ)
    (d : ℕ) (p : List ℕ) (hc : ∀ a ∈ leaves q ok d p, 1 ≤ charge a) :
    (leaves q ok d p).length ≤ work q ok charge d p := by
  induction d generalizing p with
  | zero =>
    by_cases hp : ok p = true
    · simpa [leaves,work,hp] using hc p (by simp [leaves,hp])
    · simp [leaves,work,hp]
  | succ d ih =>
    by_cases hp : ok p = true
    · simp only [leaves_succ_length,work,hp,ite_true,scan_add]
      apply Nat.le_trans _ (Nat.le_add_right _ _)
      apply Finset.sum_le_sum
      intro i hi
      apply ih (i::p)
      intro a ha
      apply hc a
      simp only [leaves,hp,ite_true,List.mem_flatMap,List.mem_range]
      exact ⟨i,Finset.mem_range.mp hi,ha⟩
    · simp [leaves_succ_length,work,hp]

end HadamardCount.Listing
