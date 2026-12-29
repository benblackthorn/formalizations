module

public import Cyc22RankTwentyRetainedCenterSignReadback
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Data.Fintype.BigOperators

public section

/-! The exact bridge from the two reduced output directions to the rank-twenty w=0 Hankel moment
receiver. Two evaluated degree-two words are independent, and each signed mate has degree at
most seven. Their literal coefficient pairs form a two-dimensional subspace of three
coordinates; signed realizations on the entire subspace come by linear combination. No
interpolation of a single full-support relation, no additional moment hypothesis and no actual
C22 capacity proof here. -/

noncomputable section
open scoped BigOperators

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

attribute [local instance] Legendre.Kary.Signed.C22PrimeNewton.primeFact

theorem c22Rank20_wzero_geometric_of_two_independent_reduced_polynomial_pairs
    (T : Finset (ZMod 11)) (hT : T.card = 5) (A B : Fin 2 → Polynomial (ZMod 11))
    (hA : ∀ i, (A i).natDegree ≤ 7) (hB : ∀ i, (B i).natDegree ≤ 2)
    (hSign : ∀ i x, (A i).eval x = c22Rank20DisjointMinusWord T x * (B i).eval x)
    (hIndependent : ∀ c : Fin 2 → ZMod 11,
      (∀ x : ZMod 11, (∑ i : Fin 2, c i * (B i).eval x) = 0) → c = 0) :
    C22Rank20DisjointMinusMaskGeometric T := by
  let coeff (i : Fin 2) (j : Fin 3) := (B i).coeff j.val
  let L := Fintype.linearCombination (ZMod 11) coeff
  let P := L.range
  have hEvalB (i : Fin 2) (x : ZMod 11) :
      (B i).eval x = ∑ j : Fin 3, coeff i j*x^j.val := by
    rw [Polynomial.eval_eq_sum_range' (show (B i).natDegree < 3 from by have h := hB i; omega) x]
    exact (Fin.sum_univ_eq_sum_range (fun j => (B i).coeff j*x^j) 3).symm
  have hEval (c : Fin 2 → ZMod 11) (x : ZMod 11) :
      (∑ j : Fin 3, (L c) j*x^j.val) = ∑ i : Fin 2, c i*(B i).eval x := by
    calc
      _ = ∑ j : Fin 3, ∑ i : Fin 2, (c i*coeff i j)*x^j.val := by
        simp only [L,Fintype.linearCombination_apply,Finset.sum_apply,Pi.smul_apply,
          smul_eq_mul,Finset.sum_mul]
      _ = ∑ i : Fin 2, ∑ j : Fin 3, (c i*coeff i j)*x^j.val := Finset.sum_comm
      _ = _ := by simp only [hEvalB,Finset.mul_sum,mul_assoc]
  have hInj : Function.Injective L := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro c hc
    apply hIndependent c
    intro x
    rw [← hEval c x,hc]
    simp
  have hDim : 2 ≤ Module.finrank (ZMod 11) P := by
    change 2 ≤ Module.finrank (ZMod 11) L.range
    rw [LinearMap.finrank_range_of_inj hInj,Module.finrank_pi,Fintype.card_fin]
  have hLift : ∀ d ∈ P, ∃ p : Polynomial (ZMod 11), p.natDegree ≤ 7 ∧
      ∀ x : ZMod 11, p.eval x = c22Rank20DisjointMinusWord T x * (∑ j : Fin 3, d j*x^j.val) := by
    intro d hd
    obtain ⟨c,hc⟩ := LinearMap.mem_range.mp hd
    let p := ∑ i : Fin 2, Polynomial.C (c i) * A i
    refine ⟨p,?_,?_⟩
    · unfold p
      refine Polynomial.natDegree_sum_le_of_forall_le _ _ ?_
      intro i _
      exact (Polynomial.natDegree_C_mul_le _ _).trans (hA i)
    · intro x
      calc
        _ = ∑ i : Fin 2, c i*(A i).eval x := by
          simp only [p,Polynomial.eval_finsetSum,Polynomial.eval_mul,Polynomial.eval_C]
        _ = c22Rank20DisjointMinusWord T x * (∑ i : Fin 2, c i*(B i).eval x) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl ?_
          intro i _
          rw [hSign i x]
          ring
        _ = _ := by rw [← hEval c x,hc]
  have hm0 : c22Rank20DisjointSignMoment (c22Rank20DisjointMinusWord T) 0 = 1 := by
    have hT0 : (∑ x ∈ T, x^(0 : ℕ)) = (5 : ZMod 11) := by
      simp only [pow_zero,Finset.sum_const,nsmul_eq_mul,mul_one,hT,Nat.cast_ofNat]
    rw [c22Rank20_disjointMinusWord_moment_eq_negativeMaskSum T 0 (by decide),hT0]
    calc
      _ = 1-(11 : ZMod 11) := by ring
      _ = 1 := by decide
  exact c22Rank20_disjointSignPlane_moments_geometric
    (c22Rank20DisjointMinusWord T) P hDim hm0 hLift

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

end
