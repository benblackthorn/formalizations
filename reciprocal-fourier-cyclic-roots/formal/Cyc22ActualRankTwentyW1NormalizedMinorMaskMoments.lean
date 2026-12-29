module

public import Cyc22RankTwentyDisjointCenteredMoments
public import Cyc22ActualRankTwentyW1OutputDegreeDetection
public import Cyc22ActualRankTwentyCoordinateOverlapAtMostOne
public import Mathlib.FieldTheory.Finite.Basic

public section

/-! Rank twenty with oriented minority sizes (3,5) and one actual output overlap. Identify the
separate absent and shared sites, carry the literal minority-exclusive mask through the same
affine chart, and derive its first four equal power sums. If the smaller output is physical
parity zero, the full weighted sign is globally reversed; the two omitted weights vanish
regardless of this convention. No search, quartic root table, field signed-row condition, or
rank-twenty exclusion. -/

noncomputable section
open scoped BigOperators

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

attribute [local instance] Legendre.Kary.Signed.C22PrimeNewton.primeFact

/-- Nth power sum of a normalized rank-twenty residue mask. -/
@[expose] def c22RankTwentyW1PowerSum (T : Finset (ZMod 11)) (n : ℕ) : ZMod 11 :=
  ∑ r ∈ T, r^n

/-- L40: the constant-sign part has zero full-field moments, leaving
the equality of consecutive moments for the four-site mask. -/
theorem c22RankTwentyW1_consecutive_powers_of_weightedMaskSign (T : Finset (ZMod 11))
    (h : ∀ k : Fin 3, (∑ r : ZMod 11, c22Rank20DisjointMinusWord T r * r^(k.val+1) * (r-1)) = 0)
    (k : Fin 3) :
    c22RankTwentyW1PowerSum T (k.val+1) = c22RankTwentyW1PowerSum T (k.val+2) := by
  let g (r : ZMod 11) := r^(k.val+1)*(r-1)
  have hTerm (r : ZMod 11) : g r = r^(k.val+2)-r^(k.val+1) := by
    change r^(k.val+1)*(r-1) = r^(k.val+1+1)-r^(k.val+1)
    rw [pow_succ r (k.val+1)]
    ring
  have hLow : k.val+1 < Fintype.card (ZMod 11)-1 := by rw [ZMod.card]; have hk := k.isLt; omega
  have hHigh : k.val+2 < Fintype.card (ZMod 11)-1 := by rw [ZMod.card]; have hk := k.isLt; omega
  have hAll : (∑ r : ZMod 11, g r) = 0 := by
    simp only [hTerm,Finset.sum_sub_distrib,
      FiniteField.sum_pow_lt_card_sub_one (ZMod 11) (k.val+1) hLow,
      FiniteField.sum_pow_lt_card_sub_one (ZMod 11) (k.val+2) hHigh,sub_self]
  have hFilter : (∑ r : ZMod 11, if r ∈ T then g r else 0) = ∑ r ∈ T, g r := by
    calc
      _ = ∑ r ∈ T, if r ∈ T then g r else 0 := by
        symm
        refine Finset.sum_subset (Finset.subset_univ T) ?_
        intro r _ hr
        rw [ite_eq_right hr]
      _ = _ := Finset.sum_congr rfl (fun r hr => ite_eq_left hr)
  have hWeight : (∑ r : ZMod 11, c22Rank20DisjointMinusWord T r * g r) =
      (∑ r : ZMod 11, g r) - (2 : ZMod 11) * (∑ r ∈ T,g r) := by
    rw [← hFilter,Finset.mul_sum,← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl ?_
    intro r _
    by_cases hr : r ∈ T <;> simp only [c22Rank20DisjointMinusWord,
      hr,ite_true,ite_false] <;> ring
  have hW : (∑ r : ZMod 11, c22Rank20DisjointMinusWord T r * g r) = 0 := by
    simpa only [g,mul_assoc] using h k
  rw [hW,hAll,zero_sub] at hWeight
  have hT : (∑ r ∈ T, g r) = 0 :=
    (mul_eq_zero.mp (neg_eq_zero.mp hWeight.symm)).resolve_left (by decide)
  have hDiff : c22RankTwentyW1PowerSum T (k.val+2) - c22RankTwentyW1PowerSum T (k.val+1) = 0 := by
    simpa only [hTerm,Finset.sum_sub_distrib,c22RankTwentyW1PowerSum] using hT
  exact (sub_eq_zero.mp hDiff).symm

/-- Width eleven makes the single-overlap condition an exact
single-absent-key condition as well. -/
theorem c22RankTwentyW1OutputSites_exists_of_overlap_one (E : Finset FourierTag22)
    (hLeft : E.toLeft.card = 11)
    (hOverlap : (c22RankTwentyOutputKeyMask E 0 ∩ c22RankTwentyOutputKeyMask E 1).card = 1) :
    Nonempty (C22RankTwentyW1OutputSites E) := by
  have hEq : ((c22RankTwentyOutputKeyMask E 0 ∪ c22RankTwentyOutputKeyMask E 1)ᶜ).card =
      (c22RankTwentyOutputKeyMask E 0 ∩ c22RankTwentyOutputKeyMask E 1).card :=
    c22RankTwenty_coordinate_omitted_card_eq_overlap_of_width_eleven E hLeft
  obtain ⟨m,hm⟩ := Finset.card_eq_one.mp (hEq.trans hOverlap)
  obtain ⟨c,hc⟩ := Finset.card_eq_one.mp hOverlap
  exact ⟨⟨m,c,hm,hc⟩⟩

namespace C22RankTwentyW1OutputSites

variable {E : Finset FourierTag22}

/-- Affine equivalence taking zero to the absent frequency and one to the shared frequency. -/
def frequencyEquiv (S : C22RankTwentyW1OutputSites E) : ZMod 11 ≃ ZMod 11 where
  toFun := S.literalOfNormalized
  invFun := fun y => (S.shared-S.absent)⁻¹*(y-S.absent)
  left_inv r := by
    change (S.shared-S.absent)⁻¹*(S.absent+(S.shared-S.absent)*r-S.absent) = r
    have h : S.absent+(S.shared-S.absent)*r-S.absent=(S.shared-S.absent)*r := by ring
    rw [h,← mul_assoc,inv_mul_cancel₀ (sub_ne_zero.mpr S.shared_ne_absent),one_mul]
  right_inv y := by
    change S.absent+(S.shared-S.absent)*((S.shared-S.absent)⁻¹*(y-S.absent)) = y
    rw [← mul_assoc,mul_inv_cancel₀ (sub_ne_zero.mpr S.shared_ne_absent),one_mul]
    ring

/-- Normalized output keys belonging to one parity alone. -/
@[expose] def normalizedMinorExclusive
    (S : C22RankTwentyW1OutputSites E) (t : Fin 2) : Finset (ZMod 11) :=
  (c22RankTwentyOutputKeyMask E t \
    c22RankTwentyOutputKeyMask E (c22RankTwentyOppositeParity t)).map
        S.frequencyEquiv.symm.toEmbedding

theorem mem_normalizedMinorExclusive (S : C22RankTwentyW1OutputSites E) (t : Fin 2) (r : ZMod 11) :
    r ∈ S.normalizedMinorExclusive t ↔
      S.literalOfNormalized r ∈ c22RankTwentyOutputKeyMask E t \
        c22RankTwentyOutputKeyMask E (c22RankTwentyOppositeParity t) := by
  constructor
  · intro h
    obtain ⟨y,hy,he⟩ := Finset.mem_map.mp h
    have hEq : y = S.literalOfNormalized r :=
      (S.frequencyEquiv.apply_symm_apply y).symm.trans (congrArg S.frequencyEquiv he)
    exact hEq ▸ hy
  · intro h
    exact Finset.mem_map.mpr ⟨S.literalOfNormalized r,h,S.frequencyEquiv.symm_apply_apply r⟩

theorem normalizedMinorExclusive_card (S : C22RankTwentyW1OutputSites E) (t : Fin 2)
    (hFive : (c22RankTwentyOutputKeyMask E t).card = 5) :
    (S.normalizedMinorExclusive t).card = 4 := by
  have hInter : ∀ s : Fin 2, c22RankTwentyOutputKeyMask E (c22RankTwentyOppositeParity s) ∩
      c22RankTwentyOutputKeyMask E s = {S.shared} := by
    rw [Fin.forall_fin_two]
    constructor
    · rw [show c22RankTwentyOppositeParity (0 : Fin 2) = 1 by decide,
          Finset.inter_comm,S.shared_exact]
    · rw [show c22RankTwentyOppositeParity (1 : Fin 2) = 0 by decide,S.shared_exact]
  rw [normalizedMinorExclusive,Finset.card_map,Finset.card_sdiff,
      hInter t,Finset.card_singleton,hFive]

private theorem c22_w1_chart_zero (S : C22RankTwentyW1OutputSites E) :
    S.literalOfNormalized 0 = S.absent := by simp [literalOfNormalized]

private theorem c22_w1_chart_one (S : C22RankTwentyW1OutputSites E) :
    S.literalOfNormalized 1 = S.shared := by unfold literalOfNormalized; ring

theorem normalizedMinorExclusive_omits_endpoints (S : C22RankTwentyW1OutputSites E) (t : Fin 2) :
    0 ∉ S.normalizedMinorExclusive t ∧ 1 ∉ S.normalizedMinorExclusive t := by
  have hParity : ∀ s : Fin 2, s=0 ∨ s=1 := Fin.forall_fin_two.2 ⟨Or.inl rfl,Or.inr rfl⟩
  have hIn : ∀ s : Fin 2, S.shared ∈ c22RankTwentyOutputKeyMask E s := by
    have hBoth : S.shared ∈ c22RankTwentyOutputKeyMask E 0 ∩ c22RankTwentyOutputKeyMask E 1 := by
      rw [S.shared_exact]
      exact Finset.mem_singleton_self _
    exact Fin.forall_fin_two.2 (Finset.mem_inter.mp hBoth)
  constructor
  · intro h
    have hM := (S.mem_normalizedMinorExclusive t 0).mp h
    rw [c22_w1_chart_zero S] at hM
    exact S.absent_off t (hParity t) (Finset.mem_sdiff.mp hM).1
  · intro h
    have hM := (S.mem_normalizedMinorExclusive t 1).mp h
    rw [c22_w1_chart_one S] at hM
    exact (Finset.mem_sdiff.mp hM).2 (hIn (c22RankTwentyOppositeParity t))

/-- The parity-zero minority reverses the global sign, not the actual
frequency labels. The two exceptional weights are zero. -/
theorem normalizedMinorExclusive_weightedSignMoments (S : C22RankTwentyW1OutputSites E)
    (t : Fin 2)
    (h : ∀ k : Fin 3, (∑ r : ZMod 11,
      c22RankTwentyW1ExclusiveSign E (S.literalOfNormalized r) * r^(k.val+1)*(r-1)) = 0)
    (k : Fin 3) :
    (∑ r : ZMod 11, c22Rank20DisjointMinusWord (S.normalizedMinorExclusive t) r *
        r^(k.val+1)*(r-1)) = 0 := by
  revert t
  rw [Fin.forall_fin_two]
  constructor
  · have hOpp : c22RankTwentyOppositeParity (0 : Fin 2) = 1 := by decide
    have hPoint (r : ZMod 11) :
        c22Rank20DisjointMinusWord (S.normalizedMinorExclusive 0) r * r^(k.val+1)*(r-1) =
        -(c22RankTwentyW1ExclusiveSign E (S.literalOfNormalized r) * r^(k.val+1)*(r-1)) := by
      by_cases h0 : r=0
      · subst r
        have hPow : k.val+1 ≠ 0 := by omega
        simp [zero_pow hPow]
      · by_cases h1 : r=1
        · subst r
          simp
        · let y := S.literalOfNormalized r
          have hm : y ≠ S.absent := fun hy =>
            h0 (S.literalOfNormalized_injective (hy.trans (c22_w1_chart_zero S).symm))
          have hc : y ≠ S.shared := fun hy =>
            h1 (S.literalOfNormalized_injective (hy.trans (c22_w1_chart_one S).symm))
          have hUnion : y ∈ c22RankTwentyOutputKeyMask E 0 ∪ c22RankTwentyOutputKeyMask E 1 := by
            by_contra hy
            have ho := Finset.mem_compl.mpr hy
            rw [S.absent_exact] at ho
            exact hm (Finset.mem_singleton.mp ho)
          have hDisj (hL : y ∈ c22RankTwentyOutputKeyMask E 0)
              (hR : y ∈ c22RankTwentyOutputKeyMask E 1) : False := by
            have hBoth := Finset.mem_inter.mpr ⟨hL,hR⟩
            rw [S.shared_exact] at hBoth
            exact hc (Finset.mem_singleton.mp hBoth)
          by_cases hL : y ∈ c22RankTwentyOutputKeyMask E 0
          · have hR : y ∉ c22RankTwentyOutputKeyMask E 1 := hDisj hL
            have hLt : y ∈ c22RankTwentyOutputKeyMask E 0 \ c22RankTwentyOutputKeyMask E 1 :=
              Finset.mem_sdiff.mpr ⟨hL,hR⟩
            have hRt : y ∉ c22RankTwentyOutputKeyMask E 1 \ c22RankTwentyOutputKeyMask E 0 :=
              fun hy => hR (Finset.mem_sdiff.mp hy).1
            change c22Rank20DisjointMinusWord (S.normalizedMinorExclusive 0) r * r^(k.val+1)*(r-1) =
              -(c22RankTwentyW1ExclusiveSign E y * r^(k.val+1)*(r-1))
            dsimp only [y] at hLt
            simp only [c22Rank20DisjointMinusWord,S.mem_normalizedMinorExclusive,hOpp,hLt,ite_true,
              c22RankTwentyW1ExclusiveSign,ite_eq_right hRt]; ring
          · have hR : y ∈ c22RankTwentyOutputKeyMask E 1 :=
                (Finset.mem_union.mp hUnion).resolve_left hL
            have hRt : y ∈ c22RankTwentyOutputKeyMask E 1 \ c22RankTwentyOutputKeyMask E 0 :=
              Finset.mem_sdiff.mpr ⟨hR,hL⟩
            have hLt : y ∉ c22RankTwentyOutputKeyMask E 0 \ c22RankTwentyOutputKeyMask E 1 :=
              fun hy => hL (Finset.mem_sdiff.mp hy).1
            change c22Rank20DisjointMinusWord (S.normalizedMinorExclusive 0) r * r^(k.val+1)*(r-1) =
              -(c22RankTwentyW1ExclusiveSign E y * r^(k.val+1)*(r-1))
            dsimp only [y] at hLt
            simp only [c22Rank20DisjointMinusWord,S.mem_normalizedMinorExclusive,hOpp,hLt,ite_false,
              c22RankTwentyW1ExclusiveSign,ite_eq_left hRt]; ring
    calc
      _ = ∑ r : ZMod 11, -(c22RankTwentyW1ExclusiveSign E (S.literalOfNormalized r) *
          r^(k.val+1)*(r-1)) := Finset.sum_congr rfl (fun r _ => hPoint r)
      _ = _ := by rw [Finset.sum_neg_distrib,h k,neg_zero]
  · have hOpp : c22RankTwentyOppositeParity (1 : Fin 2) = 0 := by decide
    simpa only [c22Rank20DisjointMinusWord,S.mem_normalizedMinorExclusive,hOpp,
      c22RankTwentyW1ExclusiveSign] using h k

end C22RankTwentyW1OutputSites

namespace C22ActualLocalOutputTwoPlane

variable {q : C22ProjectiveRoot} {E : Finset FourierTag22} {P : C22ActualLocalInputTwoPlane q E}

theorem w1_actual_normalized_minorMask_moments (C : C22ActualLocalOutputTwoPlane P)
    (hLeft : E.toLeft.card = 11) (hRight : E.toRight.card = 11)
    (hRank : (c22PhysicalProjectiveDecone q).centralRank E = 20)
    (hThree : c22RankTwentyFourierMinoritySize E = 3)
    (hFive : c22RankTwentyCoordinateMinoritySize E = 5)
    (hOverlap : (c22RankTwentyOutputKeyMask E 0 ∩ c22RankTwentyOutputKeyMask E 1).card = 1) :
    ∃ (S : C22RankTwentyW1OutputSites E) (t : Fin 2),
      (c22RankTwentyOutputKeyMask E t).card = 5 ∧
      (S.normalizedMinorExclusive t).card = 4 ∧
      0 ∉ S.normalizedMinorExclusive t ∧ 1 ∉ S.normalizedMinorExclusive t ∧
      ∀ k : Fin 3,
        c22RankTwentyW1PowerSum (S.normalizedMinorExclusive t) (k.val+1) =
          c22RankTwentyW1PowerSum (S.normalizedMinorExclusive t) (k.val+2) := by
  obtain ⟨S⟩ := c22RankTwentyW1OutputSites_exists_of_overlap_one E hLeft hOverlap
  obtain ⟨s,_h8,_h3,hCaps,hDetect⟩ := C.w1_output_caps_and_detection S hLeft hRight hRank hThree
  have hFirst : C.firstReduced ∈ Submodule.span (ZMod 11)
      ({C.firstReduced,C.secondReduced} : Set (Fin 22 → ZMod 11)) := Submodule.subset_span (by simp)
  have hSecond : C.secondReduced ∈ Submodule.span (ZMod 11)
      ({C.firstReduced,C.secondReduced} : Set (Fin 22 → ZMod 11)) := Submodule.subset_span (by simp)
  have hRaw := C.w1_literal_exclusiveSign_weighted_moments S s hDetect
    (hCaps _ hFirst).2 (hCaps _ hSecond).2 (fun w hw => (hCaps w hw).1)
  have hMin : min (c22RankTwentyOutputKeyMask E 0).card
      (c22RankTwentyOutputKeyMask E 1).card = 5 := hFive
  have hT : ∃ t : Fin 2, (c22RankTwentyOutputKeyMask E t).card = 5 := by
    rcases le_total (c22RankTwentyOutputKeyMask E 0).card
        (c22RankTwentyOutputKeyMask E 1).card with h | h
    · exact ⟨0,(min_eq_left h).symm.trans hMin⟩
    · exact ⟨1,(min_eq_right h).symm.trans hMin⟩
  obtain ⟨t,ht⟩ := hT
  obtain ⟨h0,h1⟩ := S.normalizedMinorExclusive_omits_endpoints t
  exact ⟨S,t,ht,S.normalizedMinorExclusive_card t ht,h0,h1,
    c22RankTwentyW1_consecutive_powers_of_weightedMaskSign _
        (S.normalizedMinorExclusive_weightedSignMoments t hRaw)⟩

end C22ActualLocalOutputTwoPlane

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
