/-
Copyright (c) 2026 Benedek Blackthorn. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benedek Blackthorn
-/
module

public import HadamardCount.Listing.Bareiss.Push
public import HadamardCount.Listing.Bareiss.Returns

/-!
# The invariant of the condensation

`Ready A k s` describes the state of the condensation on `A Aᵀ` after the first `k` diagonal
entries: there are at most `k` pivot rows, the previous divisor is the positive determinant
of the pivot Gram matrix, the table holds the bordered minors of the pivot rows, and each of
the first `k` rows lies in the span of the pivot rows. `Ready.skip` preserves this invariant
at a zero pivot. `Ready.take` preserves it at a positive pivot given a table that represents
the bordered minors for the enlarged pivot list. After all `m` entries, `Ready.basis` shows
that the pivot rows form a basis (`PivotBasis`). `cellBits A` is the word size
`coeffBits m n (gramBits (rowGram A))` of the elimination.
-/

public section

noncomputable section
namespace HadamardCount.Listing.Bareiss
open Elimination Matrix
variable {m n : ℕ}

/-- Coefficient word bit width used by Bareiss elimination on `rowGram A`. -/
abbrev cellBits (A : ZMat m n) : ℕ := coeffBits m n (gramBits (rowGram A))

/-- Real linear span of the rows of `A` selected by `xs`. -/
@[expose] def rowSpan (A : ZMat m n) (xs : Array (Fin m)) :=
  Submodule.span ℝ (Set.range (realRow A ∘ pivotRow xs))

theorem oldSpan_le (A : ZMat m n) (xs : Array (Fin m)) (i : Fin m) :
    rowSpan A xs ≤ rowSpan A (xs.push i) := by
  apply Submodule.span_mono
  rintro _ ⟨a,rfl⟩
  exact ⟨pushedEquiv xs i (Sum.inl a),congrArg (realRow A) (push_row xs i (Sum.inl a))⟩

theorem newRow_mem (A : ZMat m n) (xs : Array (Fin m)) (i : Fin m) :
    realRow A i ∈ rowSpan A (xs.push i) :=
  Submodule.subset_span ⟨pushedEquiv xs i (Sum.inr 0),
    congrArg (realRow A) (push_row xs i (Sum.inr 0))⟩

/-- Invariant of the condensation state `s` on `rowGram A` after inspecting the first `k`
diagonal entries. -/
structure Ready (A : ZMat m n) (k : ℕ) (s : Schur m (cellBits A)) : Prop where
  short : s.pivots.size ≤ k
  prev : s.prev.val = ((rowGram A).submatrix (pivotRow s.pivots) (pivotRow s.pivots)).det
  positive : 0<s.prev.val
  rep : Represents s.table m m (idealTable (rowGram A) s.pivots)
  covers : ∀ i : Fin m, i.val<k → realRow A i ∈ rowSpan A s.pivots

theorem Ready.det_ne {A : ZMat m n} {k : ℕ} {s : Schur m (cellBits A)} (h : Ready A k s) :
    ((rowGram A).submatrix (pivotRow s.pivots) (pivotRow s.pivots)).det ≠ 0 :=
  h.prev ▸ (ne_of_gt h.positive)

theorem Ready.skip {A : ZMat m n} {k : ℕ} {s : Schur m (cellBits A)} (h : Ready A k s)
    (hk : k<m) (hp : singleMinor (rowGram A) (pivotRow s.pivots) ⟨k,hk⟩ ⟨k,hk⟩=0) :
    Ready A (k+1) s := by
  refine ⟨by have := h.short; omega,h.prev,h.positive,h.rep,?_⟩
  intro i hi
  by_cases he : i.val<k
  · exact h.covers i he
  · have e : i=⟨k,hk⟩ := Fin.ext (show i.val = k by omega)
    subst i
    by_contra hh
    exact (ne_of_gt ((positive_pivot_iff A (pivotRow s.pivots) ⟨k,hk⟩ h.det_ne).mpr hh)) hp

theorem Ready.take {A : ZMat m n} {k : ℕ} {s : Schur m (cellBits A)} (h : Ready A k s)
    (hk : k<m) (p : Word (cellBits A))
    (ep : p.val=singleMinor (rowGram A) (pivotRow s.pivots) ⟨k,hk⟩ ⟨k,hk⟩) (hp : 0<p.val)
    (T : Grid m (cellBits A)) (hr : Represents T m m (idealTable (rowGram A)
      (s.pivots.push ⟨k,hk⟩))) :
    Ready A (k+1) ⟨T,p,s.pivots.push ⟨k,hk⟩⟩ := by
  refine ⟨by simp only [Array.size_push]; have := h.short; omega,
    ep.trans (pushed_det _ _ _).symm,hp,hr,?_⟩
  intro i hi
  by_cases he : i.val<k
  · exact oldSpan_le A s.pivots _ (h.covers i he)
  · have e : i=⟨k,hk⟩ := Fin.ext (show i.val = k by omega)
    subst i; exact newRow_mem A s.pivots _

theorem Ready.basis {A : ZMat m n} {s : Schur m (cellBits A)} (h : Ready A m s) :
    PivotBasis A s.pivots := by
  have hL := (principal_ne_iff A (pivotRow s.pivots)).mp h.det_ne
  have hdim := hL.fintype_card_le_finrank
  refine ⟨h.short,by simpa using hdim,?_,hL,fun i => h.covers i i.isLt⟩
  intro a b he; exact hL.injective (congrArg (realRow A) he)

end HadamardCount.Listing.Bareiss
