module

public import PSDifference
import PSEvalProofs

/-! First differences of squarefree polynomials on the binary cube. -/

public section
noncomputable section
open Classical
namespace PolynomialSums

variable {n D : ℕ}

private theorem mon_shift_expansion (x a : V n) (s : Finset (Fin n)) :
    mon (x + a) s + mon x s = ∑ t ∈ s.ssubsets, mon x t * mon a (s \ t) := by
  simp only [mon, Pi.add_apply, Finset.prod_add, Finset.ssubsets]
  rw [← Finset.sum_erase_add _ _ (Finset.mem_powerset_self s), Finset.sdiff_self,
    Finset.prod_empty, mul_one, add_assoc, CharTwo.add_self_eq_zero, add_zero]

private theorem mon_shift_drop (a : V n) (s : Term n (D + 1)) :
    ∃ p : Coeff n D, ∀ x, eval p x = mon (x + a) s.val + mon x s.val := by
  let term (t : s.val.ssubsets) : Term n D :=
    ⟨t.val, Nat.le_of_lt_succ <|
      (Finset.card_lt_card (Finset.mem_ssubsets.mp t.property)).trans_le s.property⟩
  let c (t : s.val.ssubsets) := mon a (s.val \ t.val)
  let basis (t : s.val.ssubsets) : Coeff n D := Pi.single (term t) 1
  refine ⟨∑ t ∈ s.val.ssubsets.attach, c t • basis t, fun x => ?_⟩
  rw [eval_sum_smul _ c basis x, mon_shift_expansion, ← Finset.sum_attach s.val.ssubsets]
  refine Finset.sum_congr rfl fun t _ => ?_
  simp [eval, basis, Pi.single_apply, term, c, mul_comm]

/-- A first difference in any direction takes degree at most D + 1 to degree at most D. -/
theorem eval_shift_drop : EvalShiftDrop := by
  intro n D f a
  choose p hp using fun s : Term n (D + 1) => mon_shift_drop a s
  refine ⟨∑ s, f s • p s, fun x => ?_⟩
  rw [eval_sum_smul Finset.univ f p x]
  simp only [hp, mul_add, Finset.sum_add_distrib]
  rfl

end PolynomialSums
