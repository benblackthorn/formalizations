module

public import Cyc22R3W1QuarticDenominator
public import Cyc22R3ReducedReverseOverlapGeometry
public import Cyc22ActualBandlimitedReducedPolynomialCapacity

public section

/-! The w=1 square presentation before any affine chart is chosen. On the actual reverse input
masks C,D, factor the same two missing sites from both reduced words. Their degree caps drop
from 6 and 2 to 4 and 0. On all eight symmetric-difference sites the common factor is nonzero,
so the two quotient evaluations retain the actual signs. Noncoincidence makes the difference of
squares nonzero; its eight literal roots force the high quotient to have degree four. Only then
normalize by its nonzero leading coefficient. -/

noncomputable section
open scoped BigOperators

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open Polynomial

attribute [local instance] Legendre.Kary.Signed.C22PrimeNewton.primeFact

/-- Two exterior polynomial quotients with one shared and two absent sites. -/
structure C22R3W1ExteriorQuotients (C D : Finset (ZMod 11)) (u v : ZMod 11 → ZMod 11) where
  /-- Unique common site of the two exterior quotient sets. -/
  overlap : ZMod 11
  /-- First residue missing from the exterior quotient sets. -/
  absentMinus : ZMod 11
  /-- Second residue missing from the exterior quotient sets. -/
  absentPlus : ZMod 11
  overlap_site : C ∩ D = {overlap}
  absent_sites : (C ∪ D)ᶜ = {absentMinus, absentPlus}
  overlap_ne_minus : overlap ≠ absentMinus
  overlap_ne_plus : overlap ≠ absentPlus
  absent_distinct : absentMinus ≠ absentPlus
  /-- Exterior quotient polynomial of degree at most four. -/
  large : Polynomial (ZMod 11)
  /-- Exterior quotient polynomial of degree zero. -/
  small : Polynomial (ZMod 11)
  large_degree_le : large.natDegree ≤ 4
  small_degree_zero : small.natDegree = 0
  small_ne_zero : small ≠ 0
  large_word : ∀ x, u x = ((X - Polynomial.C absentMinus) * (X - Polynomial.C absentPlus)).eval x *
    large.eval x
  small_word : ∀ x, v x = ((X - Polynomial.C absentMinus) * (X - Polynomial.C absentPlus)).eval x *
    small.eval x
  signs_after_cancel : ∀ x ∈ (c22R3W1HoleSet overlap absentMinus absentPlus)ᶜ,
    large.eval x = small.eval x ∨ large.eval x = -small.eval x

theorem c22R3W1_exteriorQuotients_nonempty (C D : Finset (ZMod 11))
    (hC : C.card = 5) (hD : D.card = 5) (hOverlap : (C ∩ D).card = 1)
    (u v : ZMod 11 → ZMod 11) (hU : C22InReducedPolynomialSpace 6 u)
    (hV : C22InReducedPolynomialSpace 2 v) (hSigns : C22ReducedChannelSigns C D u v)
    (hLive : u ≠ 0 ∨ v ≠ 0) : Nonempty (C22R3W1ExteriorQuotients C D u v) := by
  classical
  let Z := (C ∪ D)ᶜ
  have hUnion := Finset.card_union_add_card_inter C D
  have hZCard : Z.card = 2 := by
    rw [show Z = (C ∪ D)ᶜ from rfl, Finset.card_compl, ZMod.card]
    omega
  obtain ⟨c, hc⟩ := Finset.card_eq_one.mp hOverlap
  obtain ⟨m, n, hmn, hZ⟩ := Finset.card_eq_two.mp hZCard
  have hcIn : c ∈ C ∩ D := by rw [hc]; exact Finset.mem_singleton_self _
  have hcOut : c ∉ Z := by
    intro hz
    exact (Finset.mem_compl.mp hz) (Finset.mem_union.mpr (Or.inl (Finset.mem_inter.mp hcIn).1))
  have hcm : c ≠ m := by
    intro h
    apply hcOut
    rw [hZ, h]
    exact Finset.mem_insert_self _ _
  have hcn : c ≠ n := by
    intro h
    apply hcOut
    rw [hZ, h]
    exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  have hZeros (x : ZMod 11) (hx : x ∈ Z) : u x = 0 ∧ v x = 0 := by
    have hOff := Finset.mem_compl.mp hx
    have hOffC : x ∉ C := fun h => hOff (Finset.mem_union.mpr (Or.inl h))
    have hOffD : x ∉ D := fun h => hOff (Finset.mem_union.mpr (Or.inr h))
    have hVeq : v x = -v x := (hSigns.1 x hOffD).symm.trans (hSigns.2 x hOffC)
    have hTwo : (2 : ZMod 11) * v x = 0 := by
      rw [two_mul]
      exact (congrArg (fun t : ZMod 11 => t + v x) hVeq).trans (neg_add_cancel _)
    have hv : v x = 0 := (mul_eq_zero.mp hTwo).resolve_left (by decide)
    exact ⟨(hSigns.1 x hOffD).trans hv, hv⟩
  have hVlive : v ≠ 0 := by
    rcases c22_r3_reduced_reverse_overlap_dichotomy C D hC hD u v hU hV hSigns hLive with h | h
    · exact h.2.1
    · have hBad : (C ∩ D).card = 5 := by rw [h.2.2, Finset.inter_self, hD]
      omega
  obtain ⟨A, hA, huWord, _, _⟩ :=
    c22_reduced_exteriorFactor_exact_zero_count 6 u hU Z (fun x hx => (hZeros x hx).1)
  obtain ⟨B, hB, hvWord, _, _⟩ :=
    c22_reduced_exteriorFactor_exact_zero_count 2 v hV Z (fun x hx => (hZeros x hx).2)
  have hExt : c22ReducedExteriorFactor Z = (X - Polynomial.C m) * (X - Polynomial.C n) := by
    rw [c22ReducedExteriorFactor, hZ, Finset.prod_pair hmn]
  rw [hExt] at huWord hvWord
  have hBne : B ≠ 0 := by
    intro h
    apply hVlive
    funext x
    change v x = 0
    simpa only [h, Polynomial.eval_zero, mul_zero] using hvWord x
  refine ⟨⟨c, m, n, hc, hZ, hcm, hcn, hmn, A, B, ?_, ?_, hBne, huWord, hvWord, ?_⟩⟩
  · simpa only [hZCard] using hA
  · rw [hZCard] at hB
    omega
  · intro x hx
    have hxH := Finset.mem_compl.mp hx
    simp only [c22R3W1HoleSet, Finset.mem_insert, Finset.mem_singleton, not_or] at hxH
    have hExtNZ : ((X - Polynomial.C m) * (X - Polynomial.C n)).eval x ≠ 0 := by
      simpa only [Polynomial.eval_mul, Polynomial.eval_sub,
          Polynomial.eval_X, Polynomial.eval_C] using
        mul_ne_zero (sub_ne_zero.mpr hxH.2.1) (sub_ne_zero.mpr hxH.2.2)
    by_cases hxD : x ∈ D
    · have hxC : x ∉ C := by
        intro hxC
        have hxInter : x ∈ C ∩ D := Finset.mem_inter.mpr ⟨hxC, hxD⟩
        rw [hc, Finset.mem_singleton] at hxInter
        exact hxH.1 hxInter
      have he := hSigns.2 x hxC
      rw [huWord x, hvWord x, ← mul_neg] at he
      exact Or.inr (mul_left_cancel₀ hExtNZ he)
    · have he := hSigns.1 x hxD
      rw [huWord x, hvWord x] at he
      exact Or.inl (mul_left_cancel₀ hExtNZ he)

/-- Representation of the nonoverlap polynomial as a quartic square minus a nonzero constant. -/
structure C22R3W1QuarticSquareWitness (C D : Finset (ZMod 11)) where
  /-- Common residue removed from the quartic-square root polynomial. -/
  overlap : ZMod 11
  /-- First absent residue removed from the quartic-square root polynomial. -/
  absentMinus : ZMod 11
  /-- Second absent residue removed from the quartic-square root polynomial. -/
  absentPlus : ZMod 11
  overlap_site : C ∩ D = {overlap}
  absent_sites : (C ∪ D)ᶜ = {absentMinus, absentPlus}
  overlap_ne_minus : overlap ≠ absentMinus
  overlap_ne_plus : overlap ≠ absentPlus
  absent_distinct : absentMinus ≠ absentPlus
  /-- Cubic coefficient of the monic quartic in the square witness. -/
  a : ZMod 11
  /-- Quadratic coefficient of the monic quartic in the square witness. -/
  b : ZMod 11
  /-- Linear coefficient of the monic quartic in the square witness. -/
  c : ZMod 11
  /-- Constant coefficient of the monic quartic in the square witness. -/
  d : ZMod 11
  /-- Nonzero constant subtracted from the squared monic quartic. -/
  k : ZMod 11
  k_ne_zero : k ≠ 0
  square : c22R3W1NonoverlapRootPolynomial overlap absentMinus absentPlus =
    (c22R3W1MonicQuartic a b c d) ^ 2 - Polynomial.C k

theorem C22R3W1ExteriorQuotients.quarticSquare
    {C D : Finset (ZMod 11)} {u v : ZMod 11 → ZMod 11}
    (J : C22R3W1ExteriorQuotients C D u v)
    (hNot : ¬ C22ReducedChannelsCoincident u v) : Nonempty (C22R3W1QuarticSquareWitness C D) := by
  let A := J.large
  let B := J.small
  let F := A ^ 2 - B ^ 2
  let T := (c22R3W1HoleSet J.overlap J.absentMinus J.absentPlus)ᶜ
  let P := c22R3W1NonoverlapRootPolynomial J.overlap J.absentMinus J.absentPlus
  have hF : F ≠ 0 := by
    intro h
    have hMul : (A - B) * (A + B) = 0 := by
      calc
        _ = F := by dsimp [F]; ring
        _ = _ := h
    rcases mul_eq_zero.mp hMul with hAB | hAB
    · apply hNot
      left
      intro x
      rw [J.large_word x, J.small_word x]
      exact congrArg (fun f : Polynomial (ZMod 11) =>
        ((X - Polynomial.C J.absentMinus) * (X - Polynomial.C J.absentPlus)).eval x * f.eval x)
        (sub_eq_zero.mp hAB)
    · have hNeg : A = -B := by
        calc
          _ = (A + B) - B := by ring
          _ = _ := by rw [hAB, zero_sub]
      apply hNot
      right
      intro x
      rw [J.large_word x, J.small_word x]
      change ((X - Polynomial.C J.absentMinus) * (X - Polynomial.C J.absentPlus)).eval x *
          A.eval x = -(((X - Polynomial.C J.absentMinus) *
              (X - Polynomial.C J.absentPlus)).eval x * B.eval x)
      rw [hNeg, Polynomial.eval_neg, mul_neg]
  have hRoots : T.val ⊆ F.roots := by
    intro x hx
    apply (Polynomial.mem_roots hF).mpr
    change F.eval x = 0
    rcases J.signs_after_cancel x (show x ∈ T from hx) with h | h
    · simp only [F, A, B, Polynomial.eval_sub, Polynomial.eval_pow, h, sub_self]
    · simp only [F, A, B, Polynomial.eval_sub, Polynomial.eval_pow, h]
      ring
  have hDiv : P ∣ F := by
    change (T.val.map fun x => X - Polynomial.C x).prod ∣ F
    exact (Multiset.prod_X_sub_C_dvd_iff_le_roots hF T.val).mpr
      (Finset.val_le_iff_val_subset.mpr hRoots)
  have hP := c22R3W1_nonoverlapRootPolynomial_monic_degree J.overlap J.absentMinus J.absentPlus
    J.overlap_ne_minus J.overlap_ne_plus J.absent_distinct
  have hCard : T.card = 8 := by
    have h : P.natDegree = T.card := Polynomial.natDegree_finsetProd_X_sub_C_eq_card T id
    exact h.symm.trans hP.2
  have hLower : 8 ≤ F.natDegree := by
    rw [← hCard]
    exact Polynomial.card_le_degree_of_subset_roots hRoots
  have hA2 : (A ^ 2).natDegree ≤ 2 * A.natDegree := Polynomial.natDegree_pow_le
  have hB2 : (B ^ 2).natDegree ≤ 0 := Polynomial.natDegree_pow_le_of_le 2 J.small_degree_zero.le
  have hUpper : F.natDegree ≤ 2 * A.natDegree := by
    exact (Polynomial.natDegree_sub_le _ _).trans (max_le hA2 (hB2.trans (Nat.zero_le _)))
  have hADeg : A.natDegree = 4 := by
    have hh : A.natDegree ≤ 4 := J.large_degree_le
    omega
  have hANe : A ≠ 0 := by
    intro h
    rw [h, Polynomial.natDegree_zero] at hADeg
    omega
  have hAlpha : A.leadingCoeff ≠ 0 := fun h => hANe (Polynomial.leadingCoeff_eq_zero.mp h)
  let invLead := A.leadingCoeff⁻¹
  have hInv : invLead ≠ 0 := inv_ne_zero hAlpha
  have hBConst : B = Polynomial.C (B.coeff 0) :=
      Polynomial.eq_C_of_natDegree_eq_zero J.small_degree_zero
  have hB0 : B.coeff 0 ≠ 0 := by
    intro h
    exact J.small_ne_zero (by change B = 0; rw [hBConst, h, map_zero])
  let G := Polynomial.C invLead * A
  let k := (invLead * B.coeff 0) ^ 2
  let N := G ^ 2 - Polynomial.C k
  have hG : G.Monic := Polynomial.monic_C_mul_of_mul_leadingCoeff_eq_one (inv_mul_cancel₀ hAlpha)
  have hGD : G.natDegree = 4 := (Polynomial.natDegree_C_mul hInv).trans hADeg
  have hG2 : (G ^ 2).natDegree = 8 := by
    rw [Polynomial.natDegree_pow' (show G.leadingCoeff ^ (2 : ℕ) ≠ 0 from
      pow_ne_zero _ (by rw [hG.leadingCoeff]; exact one_ne_zero)), hGD]
  have hND : N.natDegree ≤ 8 :=
    (Polynomial.natDegree_sub_le _ _).trans (max_le hG2.le (by simp))
  have hNM : N.Monic := (hG.pow 2).sub_of_left (Polynomial.degree_lt_degree (by
    rw [Polynomial.natDegree_C, hG2]; decide))
  have hNorm : N = Polynomial.C (invLead ^ 2) * F := by
    change (Polynomial.C invLead * A) ^ 2 - Polynomial.C ((invLead * B.coeff 0) ^ 2) =
      Polynomial.C (invLead ^ 2) * (A ^ 2 - B ^ 2)
    have he : Polynomial.C (B.coeff 0) = B := hBConst.symm
    simp only [map_mul, map_pow, he]
    ring
  have hDivN : P ∣ N := by
    obtain ⟨Q, hQ⟩ := hDiv
    refine ⟨Polynomial.C (invLead ^ 2) * Q, ?_⟩
    rw [hNorm, hQ]
    ring
  have hPN : N = P := by
    have hh := Polynomial.eq_leadingCoeff_mul_of_monic_of_dvd_of_natDegree_le hP.1 hDivN
      (hND.trans hP.2.ge)
    simpa only [hNM.leadingCoeff, map_one, one_mul] using hh
  have hTop : G.coeff 4 = 1 := hGD ▸ hG.coeff_natDegree
  have hForm : G = c22R3W1MonicQuartic (G.coeff 3) (G.coeff 2) (G.coeff 1) (G.coeff 0) := by
    calc
      _ = ∑ i ∈ Finset.range 5, Polynomial.C (G.coeff i) * X ^ i := by
        simpa only [hGD] using G.as_sum_range_C_mul_X_pow
      _ = _ := by
        rw [Finset.sum_range_succ, Finset.sum_range_succ,
            Finset.sum_range_succ, Finset.sum_range_succ,
          Finset.sum_range_one, hTop, Polynomial.C_1, one_mul, pow_one, pow_zero, mul_one]
        unfold c22R3W1MonicQuartic
        ring
  refine ⟨⟨J.overlap, J.absentMinus, J.absentPlus, J.overlap_site, J.absent_sites,
    J.overlap_ne_minus, J.overlap_ne_plus, J.absent_distinct, G.coeff 3, G.coeff 2, G.coeff 1,
    G.coeff 0, k, pow_ne_zero _ (mul_ne_zero hInv hB0), ?_⟩⟩
  change P = (c22R3W1MonicQuartic (G.coeff 3) (G.coeff 2) (G.coeff 1) (G.coeff 0)) ^ 2 -
      Polynomial.C k
  rw [← hForm]
  exact hPN.symm

/-- The exact chosen normalization supplies its actual signs and degree
caps, with the large/small order explicit. -/
theorem C22MatchedJointNormalizedCRT.w1_quarticSquare_of_degreeOrder
    {q : C22ProjectiveRoot} {a b : ZMod 11 → C22MatchedCyclotomic11}
    (W : C22MatchedJointNormalizedCRT q a b)
    (hC : W.leftSupport.card = 5) (hD : W.rightSupport.card = 5)
    (hOverlap : (W.leftSupport ∩ W.rightSupport).card = 1)
    (hU : W.plusFrequencySupport.card = 7) (hV : W.minusFrequencySupport.card = 3)
    (hNot : ¬ C22ReducedChannelsCoincident W.plusReduced W.minusReduced) :
    Nonempty (C22R3W1QuarticSquareWitness W.leftSupport W.rightSupport) := by
  have hCap := W.reducedPolynomialCapacity
  have hLarge : C22InReducedPolynomialSpace 6 W.plusReduced := by
    simpa only [hU] using hCap.1
  have hSmall : C22InReducedPolynomialSpace 2 W.minusReduced := by
    simpa only [hV] using hCap.2
  obtain ⟨J⟩ := c22R3W1_exteriorQuotients_nonempty W.leftSupport W.rightSupport hC hD hOverlap
    W.plusReduced W.minusReduced hLarge hSmall W.reduced_signs W.reduced_joint_live
  exact J.quarticSquare hNot

/-- Either labeled prime-frequency order is allowed. Swapping the
reduced words preserves both the equality and opposite-sign conditions
on the same two original masks. -/
theorem C22MatchedJointNormalizedCRT.w1_quarticSquare_of_card_pair
    {q : C22ProjectiveRoot} {a b : ZMod 11 → C22MatchedCyclotomic11}
    (W : C22MatchedJointNormalizedCRT q a b)
    (hC : W.leftSupport.card = 5) (hD : W.rightSupport.card = 5)
    (hOverlap : (W.leftSupport ∩ W.rightSupport).card = 1)
    (hOrder : (W.plusFrequencySupport.card = 7 ∧ W.minusFrequencySupport.card = 3) ∨
      (W.plusFrequencySupport.card = 3 ∧ W.minusFrequencySupport.card = 7))
    (hNot : ¬ C22ReducedChannelsCoincident W.plusReduced W.minusReduced) :
    Nonempty (C22R3W1QuarticSquareWitness W.leftSupport W.rightSupport) := by
  rcases hOrder with h | h
  · exact W.w1_quarticSquare_of_degreeOrder hC hD hOverlap h.1 h.2 hNot
  · have hSigns :
        C22ReducedChannelSigns W.leftSupport W.rightSupport W.minusReduced W.plusReduced := by
      constructor
      · intro x hx
        exact (W.reduced_signs.1 x hx).symm
      · intro x hx
        simpa only [neg_neg] using (congrArg (fun t : ZMod 11 => -t) (W.reduced_signs.2 x hx)).symm
    have hNot' : ¬ C22ReducedChannelsCoincident W.minusReduced W.plusReduced := by
      intro hCoin
      apply hNot
      rcases hCoin with hEq | hNeg
      · exact Or.inl (fun x => (hEq x).symm)
      · exact Or.inr (fun x => by
          simpa only [neg_neg] using (congrArg (fun t : ZMod 11 => -t) (hNeg x)).symm)
    have hCap := W.reducedPolynomialCapacity
    have hLarge : C22InReducedPolynomialSpace 6 W.minusReduced := by
      simpa only [h.2] using hCap.2
    have hSmall : C22InReducedPolynomialSpace 2 W.plusReduced := by
      simpa only [h.1] using hCap.1
    obtain ⟨J⟩ := c22R3W1_exteriorQuotients_nonempty W.leftSupport W.rightSupport hC hD hOverlap
      W.minusReduced W.plusReduced hLarge hSmall hSigns W.reduced_joint_live.symm
    exact J.quarticSquare hNot'

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

end
