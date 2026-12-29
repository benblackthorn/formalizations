module

public import Cyc22ReducedChannelSupportDichotomy
public import Mathlib.FieldTheory.Finite.Basic

public section

/-! The first r=3,w=0 moment identity. Remove only the common exterior linear factor at the
actual missing key m. The quotient degree budgets are five and one. Exact off-shore signs put
every x≠m among the roots of the nonzero square difference, which is therefore a nonzero scalar
times (X−m)^10−1. The core scalar lemma keeps nonzero square difference explicit. The
reduced-channel adapter derives it only from a supplied noncoincident branch in the same
direction, not from an arbitrary integral normalization or from unrelated field lifts. No affine
permutation, forward/inverse scale identification, ensuing degree coefficient comparison, Gauss
count, or w=1 claim. -/

noncomputable section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

attribute [local instance] Legendre.Kary.Signed.C22PrimeNewton.primeFact

/-- Roots are all eleven prime keys other than the original missing m. -/
@[expose] def c22R3ExceptMissingPolynomial (m : ZMod 11) : Polynomial (ZMod 11) :=
  (Polynomial.X - Polynomial.C m) ^ 10 - 1

private theorem c22_eq_leadingCoeff_mul_exterior_of_all_roots
    (P : Polynomial (ZMod 11)) (hP : P ≠ 0) (S : Finset (ZMod 11))
    (hDegree : P.natDegree ≤ S.card) (hEval : ∀ x ∈ S, P.eval x = 0) :
    P = Polynomial.C P.leadingCoeff * c22ReducedExteriorFactor S := by
  have hRoots : P.roots = S.val :=
    Polynomial.roots_eq_of_natDegree_le_card_of_ne_zero hEval hDegree hP
  have hCard : Multiset.card P.roots = P.natDegree := by
    refine le_antisymm (Polynomial.card_roots' P) ?_
    rw [hRoots]
    exact hDegree
  have h := (Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C (p := P) hCard).symm
  rw [hRoots] at h
  exact h

private theorem c22_r3_missingPolynomial_eq_exterior (m : ZMod 11) :
    c22R3ExceptMissingPolynomial m = c22ReducedExteriorFactor ({m}ᶜ) := by
  have hMonicBase : ((Polynomial.X : Polynomial (ZMod 11)) ^ 10 - 1).Monic := by
    simpa only [Polynomial.C_1] using
      Polynomial.monic_X_pow_sub_C (1 : ZMod 11) (n := 10) (by decide)
  have hMonic : (c22R3ExceptMissingPolynomial m).Monic := by
    simpa only [c22R3ExceptMissingPolynomial,Polynomial.sub_comp,Polynomial.pow_comp,
      Polynomial.X_comp,Polynomial.one_comp] using hMonicBase.comp_X_sub_C m
  have hDegree : (c22R3ExceptMissingPolynomial m).natDegree ≤ 10 := by
    change ((Polynomial.X - Polynomial.C m) ^ 10 - 1).natDegree ≤ 10
    refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ ?_)
    · simpa only [Nat.mul_one] using
        Polynomial.natDegree_pow_le_of_le 10 (Polynomial.natDegree_X_sub_C_le m)
    · simp only [Polynomial.natDegree_one,Nat.zero_le]
  have hSize : (({m} : Finset (ZMod 11))ᶜ).card = 10 := by
    rw [Finset.card_compl,ZMod.card,Finset.card_singleton]
  have hEval (x : ZMod 11) (hx : x ∈ ({m} : Finset (ZMod 11))ᶜ) :
      (c22R3ExceptMissingPolynomial m).eval x = 0 := by
    have hxm : x ≠ m := fun h => (Finset.mem_compl.mp hx) (Finset.mem_singleton.mpr h)
    have hPower : (x-m) ^ (10 : ℕ) = 1 :=
      ZMod.pow_card_sub_one_eq_one (sub_ne_zero.mpr hxm)
    simp only [c22R3ExceptMissingPolynomial,Polynomial.eval_sub,Polynomial.eval_pow,
      Polynomial.eval_X,Polynomial.eval_C,Polynomial.eval_one,hPower,sub_self]
  have h := c22_eq_leadingCoeff_mul_exterior_of_all_roots
    (c22R3ExceptMissingPolynomial m) hMonic.ne_zero ({m}ᶜ) (hDegree.trans hSize.ge) hEval
  rwa [hMonic.leadingCoeff,Polynomial.C_1,one_mul] at h

/-- Exact scalar square-difference moment. The nonzero premise is
essential; pointwise signed agreement alone does not give it. -/
theorem c22_r3_square_difference_of_disjoint_signs (m : ZMod 11)
    (A B : Polynomial (ZMod 11)) (hA : A.natDegree ≤ 5) (hB : B.natDegree ≤ 1)
    (hSign : ∀ x ≠ m, A.eval x = B.eval x ∨ A.eval x = -B.eval x)
    (hNonzero : A^2 - B^2 ≠ 0) :
    ∃ lam : ZMod 11, lam ≠ 0 ∧ A^2 - B^2 = Polynomial.C lam * c22R3ExceptMissingPolynomial m := by
  have hDegree : (A^2 - B^2).natDegree ≤ (({m} : Finset (ZMod 11))ᶜ).card := by
    rw [Finset.card_compl,ZMod.card,Finset.card_singleton]
    exact (Polynomial.natDegree_sub_le _ _).trans (max_le
      (Polynomial.natDegree_pow_le_of_le 2 hA)
          ((Polynomial.natDegree_pow_le_of_le 2 hB).trans (by decide)))
  have hEval (x : ZMod 11) (hx : x ∈ ({m} : Finset (ZMod 11))ᶜ) :
      (A^2 - B^2).eval x = 0 := by
    have hxm : x ≠ m := fun h => (Finset.mem_compl.mp hx) (Finset.mem_singleton.mpr h)
    simp only [Polynomial.eval_sub,Polynomial.eval_pow]
    rcases hSign x hxm with h | h
    · rw [h,sub_self]
    · rw [h]
      ring
  refine ⟨(A^2 - B^2).leadingCoeff,Polynomial.leadingCoeff_ne_zero.mpr hNonzero,?_⟩
  rw [c22_r3_missingPolynomial_eq_exterior m]
  exact c22_eq_leadingCoeff_mul_exterior_of_all_roots (A^2 - B^2) hNonzero ({m}ᶜ) hDegree hEval

/-- Actual-key one-missing-factor adapter for the reverse reduced
words. These are the opposite normalization's degree memberships
and noncoincidence, not conditions on the original characteristic-zero
coefficient words. -/
theorem c22_r3_reverseReduced_square_moment (C D : Finset (ZMod 11)) (m : ZMod 11)
    (hDisjoint : Disjoint C D) (hCoverage : C ∪ D = Finset.univ.erase m)
    (u v : ZMod 11 → ZMod 11)
    (hU : C22InReducedPolynomialSpace 6 u) (hV : C22InReducedPolynomialSpace 2 v)
    (hSign : C22ReducedChannelSigns C D u v) (hNot : ¬ C22ReducedChannelsCoincident u v) :
    ∃ A B : Polynomial (ZMod 11),
      A.natDegree ≤ 5 ∧ B.natDegree ≤ 1 ∧
      (∀ x, u x = (x-m) * A.eval x) ∧ (∀ x, v x = (x-m) * B.eval x) ∧
      ∃ lam : ZMod 11, lam ≠ 0 ∧ A^2 - B^2 = Polynomial.C lam * c22R3ExceptMissingPolynomial m := by
  have hOff : m ∉ C ∪ D := by rw [hCoverage]; simp
  have hmC : m ∉ C := fun h => hOff (Finset.mem_union.mpr (Or.inl h))
  have hmD : m ∉ D := fun h => hOff (Finset.mem_union.mpr (Or.inr h))
  have hNeg : v m = -v m := (hSign.1 m hmD).symm.trans (hSign.2 m hmC)
  have hTwo : (2 : ZMod 11) * v m = 0 := by
    rw [two_mul]
    calc
      v m + v m = -v m + v m := congrArg (fun t : ZMod 11 => t + v m) hNeg
      _ = 0 := neg_add_cancel (v m)
  have hVm : v m = 0 := (mul_eq_zero.mp hTwo).resolve_left (by decide)
  have hUm : u m = 0 := (hSign.1 m hmD).trans hVm
  obtain ⟨A,hAd,hAE,_⟩ := c22_reduced_exteriorFactor_exact_zero_count
    6 u hU {m} (fun x hx => (Finset.mem_singleton.mp hx).symm ▸ hUm)
  obtain ⟨B,hBd,hBE,_⟩ := c22_reduced_exteriorFactor_exact_zero_count
    2 v hV {m} (fun x hx => (Finset.mem_singleton.mp hx).symm ▸ hVm)
  have hA : A.natDegree ≤ 5 := by simpa only [Finset.card_singleton] using hAd
  have hB : B.natDegree ≤ 1 := by simpa only [Finset.card_singleton] using hBd
  have hAR (x : ZMod 11) : u x = (x-m) * A.eval x := by
    simpa only [c22ReducedExteriorFactor,Finset.prod_singleton,Polynomial.eval_sub,
      Polynomial.eval_X,Polynomial.eval_C] using hAE x
  have hBR (x : ZMod 11) : v x = (x-m) * B.eval x := by
    simpa only [c22ReducedExteriorFactor,Finset.prod_singleton,Polynomial.eval_sub,
      Polynomial.eval_X,Polynomial.eval_C] using hBE x
  have hSigned (x : ZMod 11) (hx : x ≠ m) : A.eval x = B.eval x ∨ A.eval x = -B.eval x := by
    by_cases hCx : x ∈ C
    · have hDx : x ∉ D := (Finset.disjoint_left.mp hDisjoint) hCx
      have h := hSign.1 x hDx
      rw [hAR x,hBR x] at h
      exact Or.inl (mul_left_cancel₀ (sub_ne_zero.mpr hx) h)
    · have h := hSign.2 x hCx
      rw [hAR x,hBR x,← mul_neg] at h
      exact Or.inr (mul_left_cancel₀ (sub_ne_zero.mpr hx) h)
  have hNonzero : A^2 - B^2 ≠ 0 := by
    intro h
    have hProd : (A-B)*(A+B) = 0 := by
      calc
        _ = A^2-B^2 := by ring
        _ = 0 := h
    rcases mul_eq_zero.mp hProd with hEq | hSum
    · exact hNot (Or.inl (fun x => by rw [hAR x,hBR x,sub_eq_zero.mp hEq]))
    · have hNegAB : A = -B := by
        calc
          A = (A+B)-B := by simp
          _ = -B := by rw [hSum,zero_sub]
      exact hNot (Or.inr (fun x => by rw [hAR x,hBR x,hNegAB,Polynomial.eval_neg,mul_neg]))
  exact ⟨A,B,hA,hB,hAR,hBR,c22_r3_square_difference_of_disjoint_signs m A B hA hB hSigned hNonzero⟩

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

end
