/-
Copyright (c) 2026 Benedek Blackthorn. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benedek Blackthorn
-/
module

public import HadamardCount.Listing.Program.FunctionalProgram

/-!
# On a realizable Gram matrix the program runs the pivot search

`withPlan P` is the outcome of the setup, Bareiss elimination and the pivot search with the
pivot plan `P`: the output state, the time and the space. `program_uses_plan` shows that on a
realizable Gram matrix, when elimination returns the certified pivot plan `P`, the outcome of
`program` is `withPlan P`, with the charges of the setup and of the elimination.
-/

public section


namespace HadamardCount.Listing
open Instructions

/-- Outcome of setup, Bareiss elimination, and the pivot search using pivot plan `P`. -/
@[expose] def withPlan {m n : ℕ} (P : Plan m) (D : Alphabet) (B : Option ℕ) (G : ZMat m m)
    {σ : Type} (emit : ZMat m n → σ → σ) (s : σ) : Outcome σ :=
  let u := Setup.prepare n D B G
  let z := Elimination.certifiedPlan n G
  let b := gramBits G
  let w := pivotSearch P D (clippedBound D B G) b (Elimination.coeffBits m n b) G emit s
  ⟨w.outputState,u.spent+z.bitTime+w.time,u.space+z.storage+w.space⟩

theorem program_uses_plan {m n : ℕ} {G : ZMat m m} {P : Plan m}
    (hG : (realizations m n G).Nonempty) (hp : (Elimination.certifiedPlan n G).plan=some P)
    (D : Alphabet) (B : Option ℕ) {σ : Type} (emit : ZMat m n → σ → σ) (s : σ) :
    program n D B G emit s = withPlan P D B G emit s := by
  have hd : nonnegative G=true := by
    obtain ⟨A,hA⟩ := hG
    change rowGram A=G at hA
    apply (nonnegative_iff G).2
    intro i
    rw [←hA,Counting.rowGram_diag]
    exact Finset.sum_nonneg fun j _ => sq_nonneg _
  simp only [program_eq,hd,ite_true,hp,withPlan]

end HadamardCount.Listing
