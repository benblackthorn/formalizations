module

public import Mathlib.Algebra.Field.ZMod
public import Cyc22Shared93SpanCut

public section

namespace Cyc22.Shared93.Change

attribute [local instance] Legendre.Kary.Signed.C22PrimeNewton.primeFact

variable {I J F : Type} [DecidableEq I] [Field F]

/-- Elimination uses only cross products of paired entries. A nonzero
residue pivot is a genuine complex pivot, never the reverse. -/
theorem nonsingular (D : Descent) (s : Finset I)
    (A : I → J → ℂ) (B : I → J → Key)
    (read : ∀ i ∈ s, ∀ j, D.spec (A i j) (B i j)) (base : free s B) :
    free s A := by
  revert A B
  induction s using Finset.induction_on with
  | empty =>
    intro A B read base v _ i hi
    simp at hi
  | @insert p s hp ih =>
    intro A B read base
    obtain ⟨t, ht⟩ := pivot hp base
    have hA : A p t ≠ 0 :=
      fun h => ht (D.zero (read p (Finset.mem_insert_self _ _) t) h)
    apply free_insert hp t hA
    refine ih (peel A p t) (peel B p t) ?_ (free_peel hp base t ht)
    intro i hi j
    have u := read p (Finset.mem_insert_self _ _)
    have v := read i (Finset.mem_insert.mpr (Or.inr hi))
    exact D.sub (D.mul (u t) (v j)) (D.mul (v t) (u j))

theorem new_direction {s : Finset I} {p : I} (hp : p ∉ s) {A : I → J → F}
    (hf : free s A) (outside : ¬generated s p A) : free (insert p s) A := by
  intro v hv
  have h (j : J) : v p*A p j + mix s A v j = 0 := by
    rw [← mix_insert s hp]
    exact hv j
  have z : v p = 0 := by
    by_contra hn
    apply outside
    refine ⟨fun i => -(v p)⁻¹*v i, ?_⟩
    intro j
    rw [mix_scale]
    apply mul_left_cancel₀ hn
    calc
      v p*A p j = -(mix s A v j) := eq_neg_of_add_eq_zero_left (h j)
      _ = v p * (-(v p)⁻¹ * mix s A v j) := by
        rw [← mul_assoc, mul_neg, mul_inv_cancel₀ hn, neg_one_mul]
  have rest (j : J) : mix s A v j = 0 := by simpa [z] using h j
  intro i hi
  rcases Finset.mem_insert.mp hi with e|m
  · subst i
    exact z
  · exact hf v rest i m

end Cyc22.Shared93.Change
