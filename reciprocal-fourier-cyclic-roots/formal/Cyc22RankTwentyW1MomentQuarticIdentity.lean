module

public import Cyc22ActualRankTwentyW1NormalizedMinorMaskMoments
public import Mathlib.Algebra.BigOperators.Fin

public section

/-! The L40–44 quartic, without a scalar root table. A literal four-site mask with equal first
through fourth power sums has the displayed monic root polynomial over F11. The enumeration
below is the exact bijection of its four labels with Fin 4, not a search over masks. The
elementary Newton identities are checked as ring identities. -/

noncomputable section
open Polynomial
open scoped BigOperators

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

attribute [local instance] Legendre.Kary.Signed.C22PrimeNewton.primeFact

/-- The binomial coefficients in L42, written as field polynomials.
The divisors 2, 6 and 24 are units in F11. -/
@[expose] def c22RankTwentyW1MomentQuartic (m : ZMod 11) : (ZMod 11)[X] :=
  X^4 - C m*X^3 + C (m*(m-1)/2)*X^2 - C (m*(m-1)*(m-2)/6)*X +
    C (m*(m-1)*(m-2)*(m-3)/24)

theorem c22RankTwentyW1_root_product_eq_momentQuartic (T : Finset (ZMod 11))
    (hCard : T.card = 4)
    (hMom : ∀ k : Fin 3, c22RankTwentyW1PowerSum T (k.val+1) =
      c22RankTwentyW1PowerSum T (k.val+2)) :
    (∏ r ∈ T, (X - C r)) = c22RankTwentyW1MomentQuartic (c22RankTwentyW1PowerSum T 1) := by
  classical
  let e : Fin 4 ≃ ↥T := (Fintype.equivFinOfCardEq ((Fintype.card_coe T).trans hCard)).symm
  let z (i : Fin 4) : ZMod 11 := (e i).val
  let a := z 0
  let b := z 1
  let c := z 2
  let d := z 3
  let p (n : ℕ) := a^n+b^n+c^n+d^n
  let m := c22RankTwentyW1PowerSum T 1
  have hPS (n : ℕ) : p n = c22RankTwentyW1PowerSum T n := calc
    _ = ∑ i : Fin 4, (z i)^n := (Fin.sum_univ_four _).symm
    _ = ∑ t : ↥T, t.val^n := Fintype.sum_equiv e _ _ (fun _ => rfl)
    _ = _ := Finset.sum_coe_sort T (fun t : ZMod 11 => t^n)
  have h12 : c22RankTwentyW1PowerSum T 1 = c22RankTwentyW1PowerSum T 2 := hMom 0
  have h23 : c22RankTwentyW1PowerSum T 2 = c22RankTwentyW1PowerSum T 3 := hMom 1
  have h34 : c22RankTwentyW1PowerSum T 3 = c22RankTwentyW1PowerSum T 4 := hMom 2
  have hP1 : p 1 = m := hPS 1
  have hP2 : p 2 = m := (hPS 2).trans h12.symm
  have hP3 : p 3 = m := (hPS 3).trans (h23.symm.trans h12.symm)
  have hP4 : p 4 = m := (hPS 4).trans (h34.symm.trans (h23.symm.trans h12.symm))
  let e₁ := a+b+c+d
  let e₂ := a*b+a*c+a*d+b*c+b*d+c*d
  let e₃ := a*b*c+a*b*d+a*c*d+b*c*d
  let e₄ := a*b*c*d
  have he₁ : e₁ = m := by simpa only [e₁,p,pow_one] using hP1
  have hNewton₂ : e₂*2 = e₁*p 1-p 2 := by dsimp only [e₂,e₁,p]; ring
  have hNewton₃ : e₃*3 = p 3-e₁*p 2+e₂*p 1 := by dsimp only [e₃,e₂,e₁,p]; ring
  have hNewton₄ : e₄*4 = e₁*p 3-e₂*p 2+e₃*p 1-p 4 := by dsimp only [e₄,e₃,e₂,e₁,p]; ring
  have h₂ : e₂*2 = m*(m-1) := by rw [hNewton₂,hP1,hP2,he₁]; ring
  have h₃' : e₃*3 = m-m*m+e₂*m := by rw [hNewton₃,hP3,hP2,hP1,he₁]
  have h₃ : e₃*6 = m*(m-1)*(m-2) := by linear_combination 2*h₃' + m*h₂
  have h₄' : e₄*4 = m*m-e₂*m+e₃*m-m := by rw [hNewton₄,hP3,hP2,hP1,hP4,he₁]
  have h₄ : e₄*24 = m*(m-1)*(m-2)*(m-3) := by
    linear_combination 6*h₄' - (3*m)*h₂ + m*h₃
  have he₂ : e₂ = m*(m-1)/2 := (eq_div_iff_mul_eq (by decide : (2 : ZMod 11) ≠ 0)).2 h₂
  have he₃ : e₃ = m*(m-1)*(m-2)/6 := (eq_div_iff_mul_eq (by decide : (6 : ZMod 11) ≠ 0)).2 h₃
  have he₄ : e₄ = m*(m-1)*(m-2)*(m-3)/24 :=
      (eq_div_iff_mul_eq (by decide : (24 : ZMod 11) ≠ 0)).2 h₄
  calc
    _ = ∏ r : ↥T, (X-C r.val) := (Finset.prod_coe_sort T (fun r : ZMod 11 => X-C r)).symm
    _ = ∏ i : Fin 4, (X-C (z i)) := (Fintype.prod_equiv e _ _ (fun _ => rfl)).symm
    _ = (X-C a)*(X-C b)*(X-C c)*(X-C d) := Fin.prod_univ_four _
    _ = X^4-C e₁*X^3+C e₂*X^2-C e₃*X+C e₄ := by
      simp only [e₁,e₂,e₃,e₄,map_add,map_mul]
      ring
    _ = _ := by rw [he₁,he₂,he₃,he₄]; rfl

/-- The exact original mask is recovered as the set of roots in F11.
This only verifies the polynomial identity, not which scalars occur. -/
theorem c22RankTwentyW1_eval_momentQuartic_eq_zero_iff_mem (T : Finset (ZMod 11))
    (hCard : T.card = 4)
    (hMom : ∀ k : Fin 3, c22RankTwentyW1PowerSum T (k.val+1) =
      c22RankTwentyW1PowerSum T (k.val+2)) (r : ZMod 11) :
    (c22RankTwentyW1MomentQuartic (c22RankTwentyW1PowerSum T 1)).eval r = 0 ↔ r ∈ T := by
  rw [← c22RankTwentyW1_root_product_eq_momentQuartic T hCard hMom,Polynomial.eval_prod]
  simp only [Polynomial.eval_sub,Polynomial.eval_X,Polynomial.eval_C]
  constructor
  · intro hz
    by_contra hn
    exact (Finset.prod_ne_zero_iff.mpr (fun s hs =>
      sub_ne_zero.mpr (fun h : r = s => hn (h.symm ▸ hs)))) hz
  · intro hr
    exact Finset.prod_eq_zero hr (sub_self _)

namespace C22ActualLocalOutputTwoPlane

variable {q : C22ProjectiveRoot} {E : Finset FourierTag22} {P : C22ActualLocalInputTwoPlane q E}

/-- The normalized actual minority-exclusive set is the root set of
its moment quartic. Its scalar parameter is the first power sum,
not the physical absent key. -/
theorem w1_actual_normalized_minorMask_is_quartic_roots (C : C22ActualLocalOutputTwoPlane P)
    (hLeft : E.toLeft.card = 11) (hRight : E.toRight.card = 11)
    (hRank : (c22PhysicalProjectiveDecone q).centralRank E = 20)
    (hThree : c22RankTwentyFourierMinoritySize E = 3)
    (hFive : c22RankTwentyCoordinateMinoritySize E = 5)
    (hOverlap : (c22RankTwentyOutputKeyMask E 0 ∩ c22RankTwentyOutputKeyMask E 1).card = 1) :
    ∃ (S : C22RankTwentyW1OutputSites E) (t : Fin 2),
      (c22RankTwentyOutputKeyMask E t).card = 5 ∧
      (S.normalizedMinorExclusive t).card = 4 ∧
      0 ∉ S.normalizedMinorExclusive t ∧ 1 ∉ S.normalizedMinorExclusive t ∧
      ∀ r : ZMod 11,
        (c22RankTwentyW1MomentQuartic
            (c22RankTwentyW1PowerSum (S.normalizedMinorExclusive t) 1)).eval r = 0 ↔
          r ∈ S.normalizedMinorExclusive t := by
  obtain ⟨S,t,ht,hCard,h0,h1,hMom⟩ := C.w1_actual_normalized_minorMask_moments
    hLeft hRight hRank hThree hFive hOverlap
  exact ⟨S,t,ht,hCard,h0,h1,c22RankTwentyW1_eval_momentQuartic_eq_zero_iff_mem _ hCard hMom⟩

end C22ActualLocalOutputTwoPlane

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
