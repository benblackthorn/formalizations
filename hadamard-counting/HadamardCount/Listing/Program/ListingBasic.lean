/-
Copyright (c) 2026 Benedek Blackthorn. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benedek Blackthorn
-/
module

public import HadamardCount.Listing.Program.ListingRealizations
public import HadamardCount.Listing.Program.Traversal

/-!
# Listing by depth-first search over the rows

`listTo` lists the realizations of `G` by a depth-first search over its rows in input
order. Each row is a radix code below `(2E+1)^n` for the clipped entry bound
`E = clippedBound D B G`, a prefix is kept when it passes the prefix test `valid`, and each
matrix found goes to the output function. `outputs` is the list of the matrices it outputs,
and `all_outputs_correct` proves that this list holds each matrix of
`boundedRealizations D B G` exactly once and nothing else.
-/

public section


namespace HadamardCount.Listing

/-- Boolean check deciding whether row prefix `p` satisfies `valid E n D G p`. -/
@[expose] def good {m : ℕ} (E n : ℕ) (D : Alphabet) (G : ZMat m m) (p : List ℕ) : Bool :=
  decide (valid E n D G p)

/-- Valid radix-encoded row prefixes of length `d` enumerated by depth-first search. -/
@[expose] def prefixes {m : ℕ} (E n : ℕ) (D : Alphabet) (G : ZMat m m) (d : ℕ) : List (List ℕ) :=
  leaves ((radix E)^n) (good E n D G) d []

private theorem decode_drop {E m n : ℕ} (p : List ℕ) (k : ℕ) (i : Fin m)
    (hi : i.val < (p.drop k).length) : decode E m n (p.drop k) i = decode E m n p i := by
  have h : i.val < p.length - k := by simpa only [List.length_drop] using hi
  funext j
  simp only [decode_row,List.reverse_drop,List.getElem?_take_of_lt h]

theorem valid_drop {E m n : ℕ} {D : Alphabet} {G : ZMat m m} {p : List ℕ}
    (h : valid E n D G p) (k : ℕ) : valid E n D G (p.drop k) := by
  rcases h with ⟨hlen,hdiag,hD,hg⟩
  have hlen' : (p.drop k).length ≤ p.length := by simp
  refine ⟨hlen'.trans hlen,hdiag,?_,?_⟩
  · intro i hi j; rw [congrFun (decode_drop p k i hi) j]; exact hD i (hi.trans_le hlen') j
  · intro i j hi hj
    change (∑ a, decode E m n (p.drop k) i a * decode E m n (p.drop k) j a) = _
    rw [decode_drop p k i hi, decode_drop p k j hj]
    exact hg i j (hi.trans_le hlen') (hj.trans_le hlen')

theorem mem_prefixes_iff {E m n d : ℕ} {D : Alphabet} {G : ZMat m m} {p : List ℕ} :
    p ∈ prefixes E n D G d ↔
    p.length = d ∧ (∀ k ∈ p, k < (radix E)^n) ∧ valid E n D G p := by
  rw [prefixes,mem_leaves,accepted_iff_suffix]
  constructor
  · rintro ⟨hlen,_,hcode,h⟩
    have hl : p.length=d := by simpa using hlen
    refine ⟨hl,?_,?_⟩
    · simpa [←hl] using hcode
    · simpa [good] using h 0 (Nat.zero_le _)
  · rintro ⟨hl,hcode,hv⟩
    refine ⟨by simpa using hl, by simp [←hl], by simpa [←hl] using hcode,?_⟩
    intro k _; simpa [good] using valid_drop hv k

theorem prefixes_nodup {m : ℕ} (E n : ℕ) (D : Alphabet) (G : ZMat m m) (d : ℕ) :
    (prefixes E n D G d).Nodup := leaves_nodup ..


theorem clippedBound_le_clip {m : ℕ} (D : Alphabet) (B : Option ℕ) (G : ZMat m m) :
    clippedBound D B G ≤ clip B G := by cases D <;> simp [clippedBound]

theorem clippedBound_le_one {D : Alphabet} (hD : D = .sign ∨ D = .ternary) {m : ℕ}
    (B : Option ℕ) (G : ZMat m m) : clippedBound D B G ≤ 1 := by
  rcases hD with rfl|rfl <;> exact min_le_left _ _

theorem entry_clippedBound {m n : ℕ} {D : Alphabet} {B : Option ℕ} {G : ZMat m m} {A : ZMat m n}
    (hA : A ∈ boundedRealizations D B G) (i : Fin m) (j : Fin n) :
    -(clippedBound D B G : ℤ) ≤ A i j ∧ A i j ≤ (clippedBound D B G : ℤ) := by
  have hh := entry_clipped hA i j
  have hD := (hA.2 i j).1
  cases D with
  | integers => exact hh
  | sign =>
    rcases hD with h | h <;> simp only [clippedBound, Nat.cast_min, Nat.cast_one] <;> omega
  | ternary =>
    rcases hD with h | h | h <;> simp only [clippedBound, Nat.cast_min, Nat.cast_one] <;> omega

/-- Enumerate all realizations of `G` in `boundedRealizations D B G`, passing each to `emit`
starting from state `s`. -/
@[expose] def listTo {m : ℕ} (n : ℕ) (D : Alphabet) (B : Option ℕ) (G : ZMat m m)
    {σ : Type} (emit : ZMat m n → σ → σ) (s : σ) : σ :=
  let E := clippedBound D B G
  search ((radix E)^n) (good E n D G) (fun p a => emit (decode E m n p) a) m [] s

/-- List of decoded `m × n` realizations produced by the full depth-first search. -/
@[expose] def outputs {m : ℕ} (n : ℕ) (D : Alphabet) (B : Option ℕ) (G : ZMat m m) :
    List (ZMat m n) :=
  let E := clippedBound D B G
  (prefixes E n D G m).map (decode E m n)

theorem listTo_foldr {m : ℕ} (n : ℕ) (D : Alphabet) (B : Option ℕ) (G : ZMat m m)
    {σ : Type} (emit : ZMat m n → σ → σ) (s : σ) :
    listTo n D B G emit s = (outputs n D B G).foldr emit s := by
  simp only [listTo,outputs,prefixes,search_foldr,List.foldr_map]

theorem decode_prefix_inj {E m n d : ℕ} {D : Alphabet} {G : ZMat m m}
    {p q : List ℕ} (hp : p ∈ prefixes E n D G d) (hq : q ∈ prefixes E n D G d)
    (he : ∀ i : Fin m, i.val < d → decode E m n p i = decode E m n q i) : p=q := by
  obtain ⟨hpl,hpc,hpv⟩ := mem_prefixes_iff.mp hp
  obtain ⟨hql,hqc,_hqv⟩ := mem_prefixes_iff.mp hq
  apply List.reverse_injective
  apply List.ext_getElem (by simp [hpl,hql])
  intro i hi hj
  have hid : i<d := by simpa [hpl] using hi
  let a : Fin m := ⟨i, hid.trans_le (hpl ▸ hpv.1)⟩
  have hp' : p.reverse[i] < (radix E)^n := hpc _ (List.mem_reverse.mp (List.getElem_mem hi))
  have hq' : q.reverse[i] < (radix E)^n := hqc _ (List.mem_reverse.mp (List.getElem_mem hj))
  apply decodeRow_inj hp' hq'
  have H := he a hid
  change decodeRow E n ((p.reverse[i]?).getD 0) = decodeRow E n ((q.reverse[i]?).getD 0) at H
  simpa only [List.getElem?_eq_getElem hi,List.getElem?_eq_getElem hj,Option.getD_some] using H


theorem all_outputs_correct {m : ℕ} (n : ℕ) (D : Alphabet) (B : Option ℕ) (G : ZMat m m) :
    (outputs n D B G).Nodup ∧
      ∀ A : ZMat m n, A ∈ outputs n D B G ↔ A ∈ boundedRealizations D B G := by
  let E := clippedBound D B G
  refine ⟨List.Nodup.map_on (fun p hp q hq he => decode_prefix_inj hp hq
    (fun i _ => congrArg (fun M : ZMat m n => M i) he)) (prefixes_nodup E n D G m), ?_⟩
  intro A
  change A ∈ (prefixes E n D G m).map (decode E m n) ↔ _
  rw [List.mem_map]
  constructor
  · rintro ⟨p,hp,rfl⟩
    obtain ⟨hlen,_,hv⟩ := mem_prefixes_iff.mp hp
    have hi (i : Fin m) : i.val < p.length := hlen ▸ i.isLt
    refine ⟨Matrix.ext (fun i j => hv.2.2.2 i j (hi i) (hi j)),?_⟩
    intro i j; refine ⟨hv.2.2.1 i (hi i) j,?_⟩
    have hh := decodeRow_bounds E n ((p.reverse[i.val]?).getD 0) j
    cases B with
    | none => trivial
    | some b =>
      have hb : E ≤ b := (clippedBound_le_clip D (some b) G).trans (min_le_right _ _)
      change -(b:ℤ) ≤ decodeRow E n ((p.reverse[i.val]?).getD 0) j ∧ _ ≤ (b:ℤ)
      change -(E:ℤ) ≤ _ ∧ _ ≤ (E:ℤ) at hh
      change -(b:ℤ) ≤ decodeRow E n ((p.reverse[i.val]?).getD 0) j ∧
        decodeRow E n ((p.reverse[i.val]?).getD 0) j ≤ (b:ℤ)
      omega
  · intro hA
    let r (i : Fin m) := encodeRow E n (A i) (entry_clippedBound hA i)
    let p := (List.ofFn (fun i => (r i).val)).reverse
    have hlen : p.length=m := by simp [p]
    have hdec : decode E m n p = A := by
      ext i j
      simpa only [decode_row,p,List.reverse_reverse,List.getElem?_ofFn,
        dite_eq_left i.isLt,Option.getD_some] using congrFun (decode_encode (A i)
          (entry_clippedBound hA i)) j
    refine ⟨p,mem_prefixes_iff.mpr ⟨hlen,?_,?_⟩,hdec⟩
    · intro k hk
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp (List.mem_reverse.mp hk)
      exact (r i).isLt
    · have hg := hA.1
      refine ⟨hlen.le,?_,?_,?_⟩
      · intro i; rw [←hg,Counting.rowGram_diag]; exact Finset.sum_nonneg fun j _ => sq_nonneg _
      · intro i _ j; rw [hdec]; exact (hA.2 i j).1
      · intro i j _ _; rw [hdec,hg]

theorem outputs_nodup {m : ℕ} (n : ℕ) (D : Alphabet) (B : Option ℕ) (G : ZMat m m) :
    (outputs n D B G).Nodup := (all_outputs_correct n D B G).1

theorem mem_outputs {m n : ℕ} {D : Alphabet} {B : Option ℕ} {G : ZMat m m} {A : ZMat m n} :
    A ∈ outputs n D B G ↔ A ∈ boundedRealizations D B G := (all_outputs_correct n D B G).2 A

end HadamardCount.Listing
