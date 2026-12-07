/-
Copyright (c) 2026 Benedek Blackthorn. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benedek Blackthorn
-/
module


/-!
# Depth-first search

`search q ok emit d p` tests every visited prefix with `ok`, starting at `p`.
At an accepted prefix below depth `d`, it visits the children with digits less than `q`
in decreasing order.
At an accepted prefix at depth `d`, it calls `emit`. Rejection ends the branch.
The search carries the output state directly from visit to visit. `leaves` lists the
accepted nodes at depth `d`, and `search_foldr` shows that `search` folds `emit` over
this list from the right. Each prefix stores its most recent digit first.
-/

public section



namespace HadamardCount.Listing

/-- Fold `step` over indices `k - 1` down to `0`, threading state `s`. -/
@[expose] def scan {σ : Type} (step : Nat → σ → σ) : Nat → σ → σ
  | 0, s => s
  | k+1, s => scan step k (step k s)

/-- Depth-first search to depth `d` below prefix `p`, visiting child digits below `q` in
decreasing order and calling `emit` on accepted leaves. -/
@[expose] def search {σ : Type} (q : Nat) (ok : List Nat → Bool) (emit : List Nat → σ → σ) :
    Nat → List Nat → σ → σ
  | 0, p, s => if ok p then emit p s else s
  | d+1, p, s => if ok p then scan (fun i a => search q ok emit d (i :: p) a) q s else s

/-- List of all accepted prefixes at depth `d` below `p` with added digits below `q`. -/
@[expose] def leaves (q : Nat) (ok : List Nat → Bool) : Nat → List Nat → List (List Nat)
  | 0, p => if ok p then [p] else []
  | d+1, p => if ok p then (List.range q).flatMap (fun i => leaves q ok d (i :: p)) else []

/-- `x` is accepted at depth `d` below `p`: each node from `p` to `x`, both included,
passes `ok`, and each digit added is below `q`. -/
@[expose] def Accepted (q : Nat) (ok : List Nat → Bool) : Nat → List Nat → List Nat → Prop
  | 0, p, x => x = p ∧ ok p = true
  | d+1, p, x => ok p = true ∧ ∃ i < q, Accepted q ok d (i :: p) x

theorem mem_leaves {q d : Nat} {ok : List Nat → Bool} {p x : List Nat} :
    x ∈ leaves q ok d p ↔ Accepted q ok d p x := by
  induction d generalizing p with
  | zero => simp only [leaves, Accepted]; split <;> simp_all
  | succ d ih => simp only [leaves, Accepted]; split <;> simp_all [List.mem_flatMap]

theorem Accepted.drop_eq {q d : Nat} {ok : List Nat → Bool} {p x : List Nat}
    (h : Accepted q ok d p x) : x.drop d = p := by
  induction d generalizing p with
  | zero => exact h.1
  | succ d ih =>
    obtain ⟨_, i, _, hi⟩ := h
    rw [List.drop_add_one_eq_tail_drop, ih hi]
    rfl

theorem leaves_nodup (q : Nat) (ok : List Nat → Bool) (d : Nat) (p : List Nat) :
    (leaves q ok d p).Nodup := by
  induction d generalizing p with
  | zero => simp only [leaves]; split <;> simp
  | succ d ih =>
    simp only [leaves]
    split
    · apply List.pairwise_flatMap.mpr
      refine ⟨fun i _ => ih (i::p), ?_⟩
      apply (List.nodup_range (n := q)).imp
      intro i j hij x hx y hy hxy
      subst y
      have hi := (mem_leaves.mp hx).drop_eq
      have hj := (mem_leaves.mp hy).drop_eq
      exact hij (List.cons.inj (hi.symm.trans hj)).1
    · simp

/-- `x` is accepted at depth `d` below `p` exactly when `x` is `p` with `d` digits below `q`
added in front and every suffix `x.drop k` with `k ≤ d` passes `ok`. -/
theorem accepted_iff_suffix {q d : Nat} {ok : List Nat → Bool} {p x : List Nat} :
    Accepted q ok d p x ↔ x.length = d + p.length ∧ x.drop d = p ∧
      (∀ i ∈ x.take d, i < q) ∧ (∀ k ≤ d, ok (x.drop k) = true) := by
  induction d generalizing p x with
  | zero =>
    simp only [Accepted, Nat.zero_add, List.drop_zero, List.take_zero, List.not_mem_nil,
      false_implies, forall_const, true_and, Nat.le_zero, forall_eq]
    constructor
    · rintro ⟨rfl, h⟩; exact ⟨rfl, rfl, h⟩
    · rintro ⟨_, rfl, h⟩; exact ⟨rfl, h⟩
  | succ d ih =>
    constructor
    · rintro ⟨hp, i, hi, hx⟩
      obtain ⟨hlen, hdrop, hlt, hok⟩ := ih.mp hx
      have hh : d < x.length := by simp only [List.length_cons] at hlen; omega
      have hxdi : x[d] = i := by
        have he := congrArg List.head? hdrop
        simpa [List.head?_drop, List.getElem?_eq_getElem hh] using he
      refine ⟨by simp only [List.length_cons] at hlen; omega, ?_, ?_, ?_⟩
      · rw [List.drop_add_one_eq_tail_drop, hdrop]; rfl
      · rw [List.take_succ_eq_append_getElem hh]
        intro a ha
        rcases List.mem_append.mp ha with ha | ha
        · exact hlt a ha
        · have he : a = x[d] := List.mem_singleton.mp ha
          simpa only [he, hxdi] using hi
      · intro k hk
        by_cases hkd : k ≤ d
        · exact hok _ hkd
        · have he : k = d+1 := by omega
          simpa [he, List.drop_add_one_eq_tail_drop, hdrop] using hp
    · rintro ⟨hlen, hdrop, hlt, hok⟩
      have hh : d < x.length := by omega
      have hx : x.drop d = x[d] :: p := by
        rw [List.drop_eq_getElem_cons hh, hdrop]
      refine ⟨hdrop ▸ hok (d+1) (by simp), x[d], ?_, ih.mpr ⟨?_, hx, ?_, ?_⟩⟩
      · exact hlt _ (List.mem_take_iff_getElem.mpr ⟨d,by omega,rfl⟩)
      · simp only [List.length_cons]; omega
      · intro a ha
        apply hlt
        rw [List.take_succ_eq_append_getElem hh]
        exact List.mem_append_left _ ha
      · intro k hk; exact hok k (by omega)

private theorem scan_fold {α σ : Type} (f : Nat → List α) (emit : α → σ → σ) (k :
    Nat) (s : σ) :
    scan (fun i r => (f i).foldr emit r) k s = ((List.range k).flatMap f).foldr emit s := by
  induction k generalizing s with
  | zero => rfl
  | succ k ih => simp [scan, ih, List.range_succ,List.flatMap_append,List.foldr_append]

theorem search_foldr {σ : Type} (q : Nat) (ok : List Nat → Bool) (emit : List Nat → σ → σ)
    (d : Nat) (p : List Nat) (s : σ) :
    search q ok emit d p s = (leaves q ok d p).foldr emit s := by
  induction d generalizing p s with
  | zero => simp only [search,leaves]; split <;> rfl
  | succ d ih =>
    simp only [search,leaves]; split
    · simp only [ih]; exact scan_fold _ _ _ _
    · rfl

end HadamardCount.Listing
