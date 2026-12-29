module

public import Cyc22RankTwentyCommonLocalScalar
public import Cyc22RankTwentyRigidReducedPlaneGap
public import Cyc22ActualBandlimitedReducedPolynomialCapacity

public section

/-! Compare a supplied local primitive C22 input pair with a supplied jointly normalized global
frame of the *same* two field words. The common field multiplier is represented by a local unit
and therefore by one nonzero residue scalar on both labelled parity channels. Rigidity and the
smaller degree cap consequently descend to the specified local residue, with no change to the
base keys. If the physical majority is parity 1, reordering the two slots is a separate
sign-safe readback. This does not construct a full-support local lift or discharge the gap
theorem's hypotheses on an actual plane. -/

noncomputable section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

attribute [local instance] Legendre.Kary.Signed.C22PrimeNewton.primeFact
attribute [local instance] c22MatchedCyclotomic11Field
attribute [local instance] c22MatchedCyclotomic11ResidueIdeal_isPrime

private theorem c22_rankTwenty_degree_bound_unscale
    (d : ℕ) (f g : C22RankTwentyReducedWord) (c : ZMod 11) (hc : c ≠ 0)
    (hScale : ∀ x, g x = c * f x) (hPoly : C22InReducedPolynomialSpace d g) :
    C22InReducedPolynomialSpace d f := by
  obtain ⟨p, hp, hEval⟩ := hPoly
  have hInv : c⁻¹ * c = 1 := (mul_comm _ _).trans (mul_inv_cancel₀ hc)
  refine ⟨Polynomial.C c⁻¹ * p, ?_, ?_⟩
  · rw [Polynomial.natDegree_C_mul_of_isUnit (isUnit_iff_ne_zero.mpr (inv_ne_zero hc))]
    exact hp
  · intro x
    rw [Polynomial.eval_mul, Polynomial.eval_C, hEval x, hScale x, ← mul_assoc, hInv, one_mul]

/-- Both equalities compare the same original key with the same
nonzero residue scalar; no minus-channel-specific scale is allowed. -/
theorem c22_rankTwenty_fullLiftReadback_of_nonzero_scaled_channels
    (e : ℕ) (w : C22RankTwentyReducedWordPair) (u v : C22RankTwentyReducedWord)
    (c : ZMod 11) (hc : c ≠ 0)
    (hU : ∀ x, u x = c * (w.1 x + w.2 x)) (hV : ∀ x, v x = c * (w.1 x - w.2 x))
    (hRigid : C22ReducedChannelsCoincident u v)
    (hBudget : C22InReducedPolynomialSpace (e - 1) u ∨ C22InReducedPolynomialSpace (e - 1) v) :
    C22RankTwentyReducedFullLiftReadback e w := by
  constructor
  · rcases hRigid with hs | ho
    · left
      intro x
      have h := hs x
      rw [hU x, hV x] at h
      exact mul_left_cancel₀ hc h
    · right
      intro x
      have h := ho x
      rw [hU x, hV x, ← mul_neg] at h
      exact mul_left_cancel₀ hc h
  · exact hBudget.elim
      (fun h => Or.inl (c22_rankTwenty_degree_bound_unscale (e - 1) _ _ c hc hU h))
      (fun h => Or.inr (c22_rankTwenty_degree_bound_unscale (e - 1) _ _ c hc hV h))

/-- Physical parity order may be reversed to put the majority slot
first. The plus channel stays fixed, while the minus channel changes
sign, so the two options inside rigidity interchange. -/
theorem c22_rankTwenty_reducedFullLiftReadback_swap
    (e : ℕ) (w : C22RankTwentyReducedWordPair)
    (h : C22RankTwentyReducedFullLiftReadback e w) :
    C22RankTwentyReducedFullLiftReadback e (w.2, w.1) := by
  have hp (x : ZMod 11) : w.1 x + w.2 x = w.2 x + w.1 x := add_comm _ _
  have hm (x : ZMod 11) : w.1 x - w.2 x = -(w.2 x - w.1 x) := by ring
  constructor
  · rcases h.rigid with hs | ho
    · exact Or.inr (fun x => (hp x).symm.trans ((hs x).trans (hm x)))
    · refine Or.inl ?_
      intro x
      calc
        w.2 x + w.1 x = w.1 x + w.2 x := (hp x).symm
        _ = -(w.1 x - w.2 x) := ho x
        _ = w.2 x - w.1 x := by rw [hm x, neg_neg]
  · rcases h.smaller_budget with hP | hM
    · exact Or.inl ((funext hp) ▸ hP)
    · exact Or.inr (c22_rankTwenty_degree_bound_unscale (e - 1)
        (fun x => w.2 x - w.1 x) (fun x => w.1 x - w.2 x) (-1) (by decide)
        (fun x => (hm x).trans (neg_one_mul _).symm) hM)

/-- The local pair must already be primitive. The full-support and
orientation arguments are used upstream to supply the actual W, its
rigidity and the exact smaller-frequency cardinal. -/
theorem c22Actual_rankTwenty_local_fullLiftReadback_of_globalFrame
    (q : C22ProjectiveRoot)
    (a b : ZMod 11 → C22MatchedCyclotomic11AtResiduePrime q)
    (hPrim : ∃ r : ZMod 11, c22MatchedCyclotomic11LocalResidueMap q (a r) ≠ 0 ∨
      c22MatchedCyclotomic11LocalResidueMap q (b r) ≠ 0)
    (W : C22MatchedJointNormalizedCRT q
      (fun r => c22MatchedCyclotomic11LocalToField q (a r))
      (fun r => c22MatchedCyclotomic11LocalToField q (b r)))
    (e : ℕ) (hBudget : min W.plusFrequencySupport.card W.minusFrequencySupport.card = e)
    (hRigid : C22ReducedChannelsCoincident W.plusReduced W.minusReduced) :
    C22RankTwentyReducedFullLiftReadback e
      (fun r => c22MatchedCyclotomic11LocalResidueMap q (a r),
        fun r => c22MatchedCyclotomic11LocalResidueMap q (b r)) := by
  classical
  let O := C22MatchedCyclotomic11AtResiduePrime q
  let φ := c22MatchedCyclotomic11LocalToField q
  let ρ := c22MatchedCyclotomic11LocalResidueMap q
  let ρ₀ := c22MatchedCyclotomic11ResidueMap q
  let x : Sum (ZMod 11) (ZMod 11) → O := Sum.elim a b
  let y : Sum (ZMod 11) (ZMod 11) → O := Sum.elim
    (fun r => c22MatchedCyclotomic11ToLocalRing q (W.left r))
    (fun r => c22MatchedCyclotomic11ToLocalRing q (W.right r))
  have hS (i : Sum (ZMod 11) (ZMod 11)) : φ (y i) = W.scale * φ (x i) := by
    rcases i with r | r
    · exact (c22MatchedCyclotomic11LocalToField_algebraMap q (W.left r)).trans (W.left_scaled r)
    · exact (c22MatchedCyclotomic11LocalToField_algebraMap q (W.right r)).trans (W.right_scaled r)
  have hIn : ∃ i, ρ (x i) ≠ 0 := by
    obtain ⟨r, h | h⟩ := hPrim
    · exact ⟨Sum.inl r, h⟩
    · exact ⟨Sum.inr r, h⟩
  have hOutL (r : ZMod 11) : ρ (y (Sum.inl r)) = ρ₀ (W.left r) :=
    c22MatchedCyclotomic11LocalResidueMap_algebraMap q (W.left r)
  have hOutR (r : ZMod 11) : ρ (y (Sum.inr r)) = ρ₀ (W.right r) :=
    c22MatchedCyclotomic11LocalResidueMap_algebraMap q (W.right r)
  have hOut : ∃ i, ρ (y i) ≠ 0 := by
    obtain ⟨r, h⟩ := W.primitiveChannelResidue
    by_cases hL : ρ₀ (W.left r) = 0
    · by_cases hR : ρ₀ (W.right r) = 0
      · exfalso
        rcases h with hPlus | hMinus
        · exact hPlus (by change ρ₀ (W.left r + W.right r) = 0; rw [map_add, hL, hR, add_zero])
        · exact hMinus (by change ρ₀ (W.left r - W.right r) = 0; rw [map_sub, hL, hR, sub_self])
      · exact ⟨Sum.inr r, fun h => hR ((hOutR r).symm.trans h)⟩
    · exact ⟨Sum.inl r, fun h => hL ((hOutL r).symm.trans h)⟩
  obtain ⟨c, _, hScale, hUnit⟩ := c22_common_local_scalar_of_primitive_source φ
    (c22MatchedCyclotomic11LocalToField_injective q) ρ
    (c22MatchedCyclotomic11Local_isUnit_of_residue_ne_zero q) x y W.scale hS hIn
  have hc : ρ c ≠ 0 := hUnit.mpr hOut
  have hL (r : ZMod 11) : ρ₀ (W.left r) = ρ c * ρ (a r) := by
    calc
      _ = ρ (y (Sum.inl r)) := (hOutL r).symm
      _ = ρ (c * a r) := congrArg ρ (hScale (Sum.inl r))
      _ = _ := map_mul ρ _ _
  have hR (r : ZMod 11) : ρ₀ (W.right r) = ρ c * ρ (b r) := by
    calc
      _ = ρ (y (Sum.inr r)) := (hOutR r).symm
      _ = ρ (c * b r) := congrArg ρ (hScale (Sum.inr r))
      _ = _ := map_mul ρ _ _
  have hU (r : ZMod 11) : W.plusReduced r = ρ c * (ρ (a r) + ρ (b r)) := by
    change ρ₀ (W.left r + W.right r) = _
    rw [map_add, hL r, hR r, mul_add]
  have hV (r : ZMod 11) : W.minusReduced r = ρ c * (ρ (a r) - ρ (b r)) := by
    change ρ₀ (W.left r - W.right r) = _
    rw [map_sub, hL r, hR r, mul_sub]
  have hCaps := W.reducedPolynomialCapacity
  have hSmall : C22InReducedPolynomialSpace (e - 1) W.plusReduced ∨
      C22InReducedPolynomialSpace (e - 1) W.minusReduced := by
    rcases le_total W.plusFrequencySupport.card W.minusFrequencySupport.card with h | h
    · have he : W.plusFrequencySupport.card = e := (min_eq_left h).symm.trans hBudget
      exact Or.inl (by simpa only [he] using hCaps.1)
    · have he : W.minusFrequencySupport.card = e := (min_eq_right h).symm.trans hBudget
      exact Or.inr (by simpa only [he] using hCaps.2)
  exact c22_rankTwenty_fullLiftReadback_of_nonzero_scaled_channels e
    (fun r => ρ (a r), fun r => ρ (b r)) W.plusReduced W.minusReduced (ρ c) hc hU hV hRigid hSmall

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

end
