/-
Copyright (c) 2026 Benedek Blackthorn. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benedek Blackthorn
-/
module

public import HadamardCount.Listing.Program.Reconstruction
public import HadamardCount.Listing.Program.SignedComposition

/-!
# The leaf check and the search over the pivot rows

`nonnegative G` tests that every diagonal entry of `G` is nonnegative; otherwise `G` has no
realization (`no_realization_of_negative`). `boundedRealizations_clip` shows that the
clipped entry bound gives the same realizations as `B`. For a pivot plan `P`, the leaf check
`Plan.checked` takes a realization `Q` of the pivot rows, forms `A = P.candidate Q`, and
keeps it when `P.den • A = P.numerator Q`, when `A` agrees with `Q` on the pivot rows, and
when `A` is a realization of `G` over the alphabet within the entry bound. `Plan.listTo` is
the pivot search: it lists the realizations of the pivot Gram matrix `G[I,I]` and applies
the leaf check to each. `Plan.listTo_correct` shows that, for a certified plan, it outputs
each matrix of `boundedRealizations D B G` exactly once and nothing else.
-/

public section

namespace HadamardCount.Listing

/-- Boolean test checking whether every diagonal entry of `G` is nonnegative. -/
@[expose] def nonnegative {m : ℕ} (G : ZMat m m) : Bool :=
  (List.finRange m).all (fun i => decide (0 ≤ G i i))
theorem nonnegative_iff {m : ℕ} (G : ZMat m m) : nonnegative G = true ↔ ∀ i, 0≤G i i := by
  simp [nonnegative,List.all_eq_true]

theorem no_realization_of_negative {m n : ℕ} (D : Alphabet) (B : Option ℕ) (G : ZMat m m)
    (h : nonnegative G ≠ true) (A : ZMat m n) : A ∉ boundedRealizations D B G := by
  intro ha; apply h; apply (nonnegative_iff _).mpr
  intro i; rw [←ha.1,Counting.rowGram_diag]; exact Finset.sum_nonneg fun j _ => sq_nonneg _

theorem boundedRealizations_clip {m n : ℕ} (D : Alphabet) (B : Option ℕ) (G : ZMat m m) :
    (boundedRealizations D (some (clippedBound D B G)) G : Set (ZMat m n)) =
      boundedRealizations D B G := by
  ext A; constructor
  · rintro ⟨hg,h⟩; refine ⟨hg,fun i j => ⟨(h i j).1,?_⟩⟩
    cases B with
    | none => trivial
    | some b =>
      have hb : clippedBound D (some b) G ≤ b :=
        (clippedBound_le_clip D _ G).trans (min_le_right _ _)
      have hh := (h i j).2
      unfold InEntryBound at hh ⊢; omega
  · intro ha; exact ⟨ha.1,fun i j => ⟨(ha.2 i j).1,entry_clippedBound ha i j⟩⟩

/-- `Decidable` instance for `InEntryBound B z`. -/
scoped instance (B : Option ℕ) (z : ℤ) : Decidable (InEntryBound B z) := by
    cases B <;> unfold InEntryBound <;> infer_instance

/-- `Decidable` instance for membership in `boundedRealizations D B G`. -/
scoped instance {m n : ℕ} (D : Alphabet) (B : Option ℕ) (G : ZMat m m) (A : ZMat m n) :
    Decidable (A ∈ boundedRealizations D B G) :=
  let T := (List.finRange m).all (fun i => (List.finRange m).all (fun j =>
    decide (rowGram A i j = G i j))) &&
    (List.finRange m).all (fun i => (List.finRange n).all (fun j =>
      decide (D.Allows (A i j) ∧ InEntryBound B (A i j))))
  decidable_of_iff (T = true) (by
    simp only [T,Bool.and_eq_true,List.all_eq_true,List.mem_finRange,forall_true_left,
      decide_eq_true_eq]
    constructor
    · rintro ⟨g,h⟩; exact ⟨Matrix.ext g,h⟩
    · rintro ⟨g,h⟩; exact ⟨fun i j => congrArg (fun U : ZMat m m => U i j) g,h⟩)

/-- Predicate that candidate `A` satisfies exact division by `P.den`, agrees with `Q` on the
pivot rows, and belongs to `boundedRealizations D B G`. -/
@[expose] def Plan.verify {m n : ℕ} (P : Plan m) (D : Alphabet) (B : Option ℕ) (G : ZMat m m)
    (Q : ZMat P.r n) (A : ZMat m n) : Prop :=
  P.den • A = P.numerator Q ∧ A.submatrix P.row id = Q ∧ A ∈ boundedRealizations D B G

/-- `Decidable` instance for `P.verify D B G Q A`. -/
scoped instance {m n : ℕ} (P : Plan m) (D : Alphabet) (B : Option ℕ) (G : ZMat m m)
    (Q : ZMat P.r n) (A : ZMat m n) : Decidable (P.verify D B G Q A) := by
  unfold Plan.verify; infer_instance

/-- Return `some (P.candidate Q)` when it passes `P.verify D B G Q`, and `none` otherwise. -/
@[expose] def Plan.checked {m n : ℕ} (P : Plan m) (D : Alphabet) (B : Option ℕ) (G : ZMat m m)
    (Q : ZMat P.r n) : Option (ZMat m n) :=
  let A := P.candidate Q
  if P.verify D B G Q A then some A else none

theorem Plan.checked_iff {m n : ℕ} {P : Plan m} {D : Alphabet} {B : Option ℕ} {G : ZMat m m}
    (hc : P.Certified n G) (Q : ZMat P.r n) (A : ZMat m n) :
    P.checked D B G Q = some A ↔ A.submatrix P.row id = Q ∧ A ∈ boundedRealizations D B G := by
  constructor
  · unfold Plan.checked; dsimp only; split
    next h => intro he; cases he; exact h.2
    next _ => simp
  · rintro ⟨rfl,ha⟩; unfold Plan.checked; dsimp only; rw [P.candidate_rows hc ha.1]
    apply ite_eq_left; exact ⟨(P.forces hc ha.1).symm,rfl,ha⟩

/-- Enumerate realizations of `G` by searching over the pivot submatrix `G[P.row, P.row]` and
emitting each matrix accepted by `P.checked`. -/
@[expose] def Plan.listTo {m n : ℕ} (P : Plan m) (D : Alphabet) (B : Option ℕ) (G : ZMat m m)
    {σ : Type} (emit : ZMat m n → σ → σ) (s : σ) : σ :=
  compositionListTo n D B (G.submatrix P.row P.row)
    (fun Q a => (P.checked D B G Q).elim a (fun A => emit A a)) s

theorem Plan.listTo_fold {m n : ℕ} (P : Plan m) (D : Alphabet) (B : Option ℕ) (G : ZMat m m)
    {σ : Type} (emit : ZMat m n → σ → σ) (s : σ) :
    P.listTo D B G emit s =
      ((outputs n D B (G.submatrix P.row P.row)).filterMap (P.checked D B G)).foldr emit s := by
  rw [Plan.listTo,compositionListTo_eq,listTo_foldr,List.foldr_filterMap]
  congr 1; funext Q a; cases P.checked D B G Q <;> rfl

theorem Plan.listTo_correct {m n : ℕ} {P : Plan m} (D : Alphabet) (B : Option ℕ) (G : ZMat m m)
    (hc : P.Certified n G) :
    (P.listTo (n:=n) D B G List.cons []).Nodup ∧
      ∀ A : ZMat m n, A ∈ P.listTo D B G List.cons [] ↔ A ∈ boundedRealizations D B G := by
  rw [Plan.listTo_fold]; simp only [List.foldr_cons_nil]
  constructor
  · apply List.Pairwise.filterMap _ _ (outputs_nodup n D B _)
    intro q r h A hA B' hB he
    subst B'
    exact h (((P.checked_iff hc q A).mp hA).1.symm.trans ((P.checked_iff hc r A).mp hB).1)
  · intro A; rw [List.mem_filterMap]; constructor
    · rintro ⟨q,_,hq⟩; exact ((P.checked_iff hc q A).mp hq).2
    · intro ha
      refine ⟨A.submatrix P.row id,mem_outputs.mpr ⟨?_,fun i j => ha.2 _ _⟩,
        (P.checked_iff hc _ _).mpr ⟨rfl,ha⟩⟩
      ext i j; exact congrArg (fun X : ZMat m m => X (P.row i) (P.row j)) ha.1

end HadamardCount.Listing
