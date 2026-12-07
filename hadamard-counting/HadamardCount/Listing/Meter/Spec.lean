/-
Copyright (c) 2026 Benedek Blackthorn. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benedek Blackthorn
-/
module

public import HadamardCount.Listing.Meter.Bounds
public import HadamardCount.Listing.Program.PivotSearch
public import HadamardCount.Listing.Bareiss.Finish

/-!
# The specification of the listing program

`ProgramSpec` adds to `ProgramBounds` the facts about the method of Theorem 5.1. On a
realizable Gram matrix `G`, Bareiss elimination returns a certified pivot plan whose
number of pivot rows is the rank of `G`, whose denominator is the positive determinant of
the pivot Gram matrix and whose coefficients are the Cramer numerators; the plan recovers
every realization from its pivot rows by exact division; and the program then runs the
pivot search with that plan. The row scan with pruning by the remaining squared norm
outputs the same rows, in the same order, as the scan of all radix codes filtered by
squared norm. `programSpec_of_counts` proves it from the two counting bounds.
-/

public section


namespace HadamardCount.Listing
open Instructions
open Elimination Bareiss

/-- `ProgramBounds`, the pivot-plan facts of Theorem 5.1 on realizable Gram matrices, and
the agreement of the row scan with the scan of all radix codes filtered by squared norm. -/
@[expose] def ProgramSpec : Prop :=
    ProgramBounds ∧
    (∀ (m n : ℕ) (G : ZMat m m), (realizations m n G).Nonempty →
      ∃ P : Plan m, (certifiedPlan n G).plan=some P ∧ P.Certified n G ∧
        P.r=((Int.castRingHom ℝ).mapMatrix G).rank ∧
        0<P.den ∧ P.den=(G.submatrix P.row P.row).det ∧
        (∀ i a, P.coeff i a=cramerCoeff G P.row i a) ∧
        (∀ A : ZMat m n, rowGram A=G → P.candidate (A.submatrix P.row id)=A) ∧
        (∀ (D : Alphabet) (B : Option ℕ) {σ : Type} (emit : ZMat m n → σ → σ) (s : σ),
          program n D B G emit s = withPlan P D B G emit s)) ∧
    (∀ (E n : ℕ) (t : ℤ) {σ : Type} (emit : ℕ → σ → σ) (s : σ),
      (Search.scanRow E emit n 0 t s).outputState =
        RowScan.rowScan E n (fun v x => if Search.rowNormSq E n v=t then emit v x else x) s)

/-- `ProgramSpec` follows from the per-row bound of Theorem 3.1 and the trace-cap bound of
Theorem 3.3. -/
theorem programSpec_of_counts (hs : Counting.MultiscalePerRowBound)
    (ht : Counting.SingleScaleTraceCapBound) :
    ProgramSpec := by
  refine ⟨program_spec_of_counts hs ht,?_,?_⟩
  · intro m n G hG
    obtain ⟨A,hA⟩ := hG
    change rowGram A=G at hA; subst G
    obtain ⟨R,hp,hc,_,hr,hd,hcoef⟩ := realizable_pivot_search A
    refine ⟨R.plan,hp,hc,hr,hc.1,hd,hcoef,fun _ he => Plan.candidate_rows hc he,?_⟩
    intro D B σ emit s
    exact program_uses_plan ⟨A,rfl⟩ hp D B emit s
  · intro E n t σ emit s
    exact (Search.scanRow_spec E emit n 0 t s).1.trans (Search.row_eq_filtered
      E n t emit s)

end HadamardCount.Listing
