module

import Mathlib.Algebra.Order.Ring.Star
public import Cyc22PaleySixFieldPascal

/-! The shared degree-six/degree-three obstruction excludes both 6+4 and 7+3. -/

public section

open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact BelowDegree bounded_roots)
attribute [local instance] primeFact

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.EvenCenter
namespace Upper

private theorem below_six {A B : Polynomial F} (ha : BelowDegree A 6)
    (hb : BelowDegree B 3) : BelowDegree (A + B) 6 ∧ BelowDegree (A - B) 6 := by
  have hA : A.natDegree < 6 := by
    rcases ha with rfl | h
    · simp
    · exact h
  have hB : B.natDegree < 6 := by
    rcases hb with rfl | h
    · simp
    · omega
  have hm := max_lt_iff.mpr ⟨hA, hB⟩
  constructor
  · exact Or.inr (lt_of_le_of_lt (Polynomial.natDegree_add_le _ _) hm)
  · rw [sub_eq_add_neg]
    apply Or.inr
    apply lt_of_le_of_lt (Polynomial.natDegree_add_le _ _)
    rw [Polynomial.natDegree_neg]
    exact hm

private theorem vanishes {a b : F} (hp : a + b = 0) (hm : a - b = 0) : b = 0 := by
  rw [sub_eq_zero.mp hm, ← two_mul] at hp
  exact (mul_eq_zero.mp hp).resolve_left (show (2 : F) ≠ 0 by decide)

theorem no_middle {C D : Keys} (h : SixField.Fault 6 3 C D) :
    ¬ ((6 ≤ C.card ∧ 3 ≤ D.card) ∨ (6 ≤ D.card ∧ 3 ≤ C.card)) := by
  obtain ⟨A, B, ha, hb, hne, hp, hm⟩ := h
  obtain ⟨hs, ht⟩ := below_six ha hb
  rintro (⟨hc, hd⟩ | ⟨hd, hc⟩)
  · have e : A + B = 0 := bounded_roots hs hc (by
      intro i hi
      rw [Polynomial.eval_add]
      exact hp i hi)
    refine hne (bounded_roots hb hd ?_)
    intro i hi
    refine vanishes ?_ (hm i hi)
    rw [← Polynomial.eval_add, e, Polynomial.eval_zero]
  · have e : A - B = 0 := bounded_roots ht hd (by
      intro i hi
      rw [Polynomial.eval_sub]
      exact hm i hi)
    refine hne (bounded_roots hb hc ?_)
    intro i hi
    apply vanishes (hp i hi)
    rw [← Polynomial.eval_sub, e, Polynomial.eval_zero]

end Upper
end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.EvenCenter
