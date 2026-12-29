module

public import Cyc22ActualRankTwentyLocalOutputTwoPlane
public import Cyc22ReducedPrimePolynomialExteriorCount
public import Mathlib.Algebra.Polynomial.Coeff
public import Mathlib.Algebra.Polynomial.Degree.Operations

public section

/-! Rank twenty, one output overlap: the literal single absent key is removed from the
degree-two minority output projection. Its separately named shared key is not removed. If the
projected difference detects nonzero words in the two-dimensional residue chart, the two affine
quotients are independent in their constant/slope coordinates and therefore exhaust all affine
polynomials. This includes the exact quotients 1 and X used in the written sign argument. -/

noncomputable section
open Polynomial
open scoped BigOperators

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

attribute [local instance] Legendre.Kary.Signed.C22PrimeNewton.primeFact

/-- Actual original output keys in one literal physical parity. -/
@[expose] def c22RankTwentyOutputKeyMask (E : Finset FourierTag22) (t : Fin 2) : Finset (ZMod 11) :=
  Finset.univ.filter (fun r => Sum.inl (c22ActualSiteAtCRT t r) ∈ E)

/-- At rank twenty, w=1 means one absent key and one shared key. They
are not two roots of an exterior factor, as in the cap-ten problem. -/
structure C22RankTwentyW1OutputSites (E : Finset FourierTag22) where
  /-- Unique absent frequency in the rank-twenty output mask. -/
  absent : ZMod 11
  /-- Unique frequency common to the rank-twenty output layers. -/
  shared : ZMod 11
  absent_exact : (c22RankTwentyOutputKeyMask E 0 ∪ c22RankTwentyOutputKeyMask E 1)ᶜ = {absent}
  shared_exact : c22RankTwentyOutputKeyMask E 0 ∩ c22RankTwentyOutputKeyMask E 1 = {shared}

/-- The undivided minority-frequency output: it equals negative twice
that channel for the actual negative coordinate convention. If the
majority input parity is one, reverse the second output sign first. -/
@[expose] def c22RankTwentyOutputMinorityProjection (sRow : Fin 2) (w : Fin 22 → ZMod 11)
    (r : ZMod 11) : ZMod 11 :=
  w (c22ActualSiteAtCRT 0 r) - (-1 : ZMod 11)^sRow.val * w (c22ActualSiteAtCRT 1 r)

private theorem c22_eval_eq_affine_of_natDegree_le_one
    (Q : (ZMod 11)[X]) (hQ : Q.natDegree ≤ 1) (r : ZMod 11) :
    Q.eval r = Q.coeff 0 + Q.coeff 1 * r := by
  have hForm : Q = C (Q.coeff 0) + C (Q.coeff 1) * X := by
    ext n
    cases n with
    | zero => simp [Polynomial.coeff_C]
    | succ n =>
      cases n with
      | zero => simp [Polynomial.coeff_C]
      | succ n =>
        have hLt : Q.natDegree < n.succ.succ := by omega
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt hLt]
        simp
  calc
    _ = (C (Q.coeff 0) + C (Q.coeff 1) * X).eval r :=
        congrArg (fun p : (ZMod 11)[X] => p.eval r) hForm
    _ = _ := by simp only [Polynomial.eval_add, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_X]

private theorem c22_oneHole_affine_quotient (w : ZMod 11 → ZMod 11) (m : ZMod 11)
    (hPoly : C22InReducedPolynomialSpace 2 w) (hm : w m = 0) :
    ∃ a b : ZMod 11, ∀ r : ZMod 11, w r = (r-m) * (a+b*r) := by
  have hZ : ∀ r ∈ ({m} : Finset (ZMod 11)), w r = 0 := by
    intro r hr
    rw [Finset.mem_singleton.mp hr]
    exact hm
  obtain ⟨Q,hQ,hEval,_hOff,_hCount⟩ :=
    c22_reduced_exteriorFactor_exact_zero_count 2 w hPoly {m} hZ
  have hQ' : Q.natDegree ≤ 1 := by simpa only [Finset.card_singleton] using hQ
  refine ⟨Q.coeff 0,Q.coeff 1,?_⟩
  intro r
  rw [hEval r, c22_eval_eq_affine_of_natDegree_le_one Q hQ']
  simp only [c22ReducedExteriorFactor,Finset.prod_singleton,Polynomial.eval_sub,
    Polynomial.eval_X,Polynomial.eval_C]

private theorem c22_twoAffine_coords_surj {F : Type*} [Field F] (a b c d : F)
    (h : ∀ u v : F, u*a+v*c = 0 → u*b+v*d = 0 → u = 0 ∧ v = 0)
    (x y : F) : ∃ u v : F, u*a+v*c = x ∧ u*b+v*d = y := by
  let δ := a*d-b*c
  have hδ : δ ≠ 0 := by
    intro hδ0
    have hMul : a*d=b*c := sub_eq_zero.mp hδ0
    have hC : c*b+(-a)*d = 0 := calc
      _ = b*c-a*d := by ring
      _ = 0 := sub_eq_zero.mpr hMul.symm
    have hD : d*a+(-b)*c = 0 := calc
      _ = a*d-b*c := by ring
      _ = 0 := sub_eq_zero.mpr hMul
    have ha : a = 0 := neg_eq_zero.mp (h c (-a) (by ring) hC).2
    have hb : b = 0 := neg_eq_zero.mp (h d (-b) hD (by ring)).2
    exact one_ne_zero (h 1 0 (by simp [ha]) (by simp [hb])).1
  refine ⟨δ⁻¹*(x*d-c*y),δ⁻¹*(a*y-x*b),?_ ,?_⟩
  · calc
      _ = δ⁻¹ * (δ*x) := by dsimp only [δ]; ring
      _ = _ := by rw [← mul_assoc,inv_mul_cancel₀ hδ,one_mul]
  · calc
      _ = δ⁻¹ * (δ*y) := by dsimp only [δ]; ring
      _ = _ := by rw [← mul_assoc,inv_mul_cancel₀ hδ,one_mul]

namespace C22ActualLocalOutputTwoPlane

variable {q : C22ProjectiveRoot} {E : Finset FourierTag22} {P : C22ActualLocalInputTwoPlane q E}

/-- The quotient map of the literal minority output is onto the affine
polynomial space, under the stated detection and degree hypotheses. -/
theorem oneHole_minority_affine_onto (C : C22ActualLocalOutputTwoPlane P)
    (sites : C22RankTwentyW1OutputSites E) (sRow : Fin 2)
    (hDetect : ∀ w : Fin 22 → ZMod 11,
      w ∈ Submodule.span (ZMod 11) ({C.firstReduced,C.secondReduced} : Set (Fin 22 → ZMod 11)) →
      c22RankTwentyOutputMinorityProjection sRow w = 0 → w = 0)
    (hFirst : C22InReducedPolynomialSpace 2
        (c22RankTwentyOutputMinorityProjection sRow C.firstReduced))
    (hSecond : C22InReducedPolynomialSpace 2
        (c22RankTwentyOutputMinorityProjection sRow C.secondReduced))
    (x y : ZMod 11) :
    ∃ w : Fin 22 → ZMod 11,
      w ∈ Submodule.span (ZMod 11) ({C.firstReduced,C.secondReduced} : Set (Fin 22 → ZMod 11)) ∧
      ∀ r : ZMod 11, c22RankTwentyOutputMinorityProjection sRow w r =
          (r-sites.absent) * (x+y*r) := by
  let m := sites.absent
  have hNo : m ∉ c22RankTwentyOutputKeyMask E 0 ∪ c22RankTwentyOutputKeyMask E 1 :=
    Finset.mem_compl.mp (by rw [sites.absent_exact]; exact Finset.mem_singleton_self _)
  have h0 : Sum.inl (c22ActualSiteAtCRT 0 m) ∉ E := fun h =>
    hNo (Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)))
  have h1 : Sum.inl (c22ActualSiteAtCRT 1 m) ∉ E := fun h =>
    hNo (Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)))
  have hZeroFirst : c22RankTwentyOutputMinorityProjection sRow C.firstReduced m = 0 := by
    simp only [c22RankTwentyOutputMinorityProjection,firstReduced,Function.comp_apply,
      C.first_supported _ h0,C.first_supported _ h1,map_zero,mul_zero,sub_zero]
  have hZeroSecond : c22RankTwentyOutputMinorityProjection sRow C.secondReduced m = 0 := by
    simp only [c22RankTwentyOutputMinorityProjection,secondReduced,Function.comp_apply,
      C.second_supported _ h0,C.second_supported _ h1,map_zero,mul_zero,sub_zero]
  obtain ⟨a,b,hA⟩ := c22_oneHole_affine_quotient _ m hFirst hZeroFirst
  obtain ⟨c,d,hB⟩ := c22_oneHole_affine_quotient _ m hSecond hZeroSecond
  have hProj (u v r : ZMod 11) :
      c22RankTwentyOutputMinorityProjection sRow (u • C.firstReduced + v • C.secondReduced) r =
        (r-m) * ((u*a+v*c)+(u*b+v*d)*r) := by
    have hLin :
        c22RankTwentyOutputMinorityProjection sRow (u • C.firstReduced + v • C.secondReduced) r =
         u * c22RankTwentyOutputMinorityProjection sRow C.firstReduced r +
         v * c22RankTwentyOutputMinorityProjection sRow C.secondReduced r := by
      simp only [c22RankTwentyOutputMinorityProjection,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
      ring
    rw [hLin,hA r,hB r]
    ring
  have hInd (u v : ZMod 11) (hConst : u*a+v*c = 0) (hSlope : u*b+v*d = 0) :
      u = 0 ∧ v = 0 := by
    let w : Fin 22 → ZMod 11 := u • C.firstReduced + v • C.secondReduced
    have hw : w ∈ Submodule.span (ZMod 11)
        ({C.firstReduced,C.secondReduced} : Set (Fin 22 → ZMod 11)) :=
      (Submodule.mem_span_pair (R := ZMod 11)).mpr ⟨u,v,rfl⟩
    have hZ : c22RankTwentyOutputMinorityProjection sRow w = 0 := by
      funext r
      change c22RankTwentyOutputMinorityProjection sRow
          (u • C.firstReduced + v • C.secondReduced) r = 0
      simp only [hProj,hConst,hSlope,zero_mul,add_zero,mul_zero]
    have hW := hDetect w hw hZ
    exact C.reduced_independent u v (fun r => congrFun hW r)
  obtain ⟨u,v,hConst,hSlope⟩ := c22_twoAffine_coords_surj a b c d hInd x y
  refine ⟨u • C.firstReduced + v • C.secondReduced,
    (Submodule.mem_span_pair (R := ZMod 11)).mpr ⟨u,v,rfl⟩,?_⟩
  intro r
  rw [hProj,hConst,hSlope]

end C22ActualLocalOutputTwoPlane

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
