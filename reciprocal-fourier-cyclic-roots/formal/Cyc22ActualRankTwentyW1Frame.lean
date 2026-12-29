module

public import Cyc22RankTwentyW1NormalizedQuarticRootTable

public section

/-! Package the actual oriented rank-twenty one-overlap witnesses used by the later affine row
proof, keeping its exact S and t. The time sets A, B and C retain their original keys in F₁₁.
Only T uses the affine frequency coordinate. -/

noncomputable section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

/-- Local input and output planes for the eight-three split with one shared output. -/
structure C22ActualRankTwentyW1Frame (q : C22ProjectiveRoot) (E : Finset FourierTag22) where
  /-- Localized input plane of the rank-twenty configuration. -/
  inputPlane : C22ActualLocalInputTwoPlane q E
  /-- Localized output plane associated to the chosen input plane. -/
  outputPlane : C22ActualLocalOutputTwoPlane inputPlane
  /-- Parity carrying eight of the selected Fourier residues. -/
  aTag : Fin 2
  aCard : (c22RankTwentySelectedFourierResidues E aTag).card = 8
  bCard : (c22RankTwentySelectedFourierResidues E (c22RankTwentyOppositeParity aTag)).card = 3
  /-- Selected output positions of the rank-twenty configuration. -/
  S : C22RankTwentyW1OutputSites E
  /-- Output parity with five keys. -/
  t : Fin 2
  tCard : (c22RankTwentyOutputKeyMask E t).card = 5
  normalized_cases :
    (c22RankTwentyW1PowerSum (S.normalizedMinorExclusive t) 1 = 5 ∧
      S.normalizedMinorExclusive t = {3,7,8,9}) ∨
    (c22RankTwentyW1PowerSum (S.normalizedMinorExclusive t) 1 = 10 ∧
      S.normalizedMinorExclusive t = {3,4,5,9})

namespace C22ActualRankTwentyW1Frame

variable {q : C22ProjectiveRoot} {E : Finset FourierTag22}

/-- Parity carrying the other three selected Fourier residues. -/
@[expose] def bTag (W : C22ActualRankTwentyW1Frame q E) : Fin 2 :=
  c22RankTwentyOppositeParity W.aTag

/-- Eight selected frequency residues in the larger layer. -/
@[expose] def A (W : C22ActualRankTwentyW1Frame q E) : Finset (ZMod 11) :=
  c22RankTwentySelectedFourierResidues E W.aTag

/-- Three selected frequency residues in the smaller layer. -/
@[expose] def B (W : C22ActualRankTwentyW1Frame q E) : Finset (ZMod 11) :=
  c22RankTwentySelectedFourierResidues E W.bTag

/-- Complement of the eight selected frequency residues. -/
@[expose] def C (W : C22ActualRankTwentyW1Frame q E) : Finset (ZMod 11) := W.Aᶜ

/-- Normalized residues exclusive to the marked output layer. -/
@[expose] def T (W : C22ActualRankTwentyW1Frame q E) : Finset (ZMod 11) :=
  W.S.normalizedMinorExclusive W.t

theorem A_card (W : C22ActualRankTwentyW1Frame q E) : W.A.card = 8 := W.aCard

theorem B_card (W : C22ActualRankTwentyW1Frame q E) : W.B.card = 3 := W.bCard

theorem C_card (W : C22ActualRankTwentyW1Frame q E) : W.C.card = 3 := by
  have h : W.C.card + W.A.card = 11 := by
    simpa only [C,ZMod.card] using Finset.card_compl_add_card W.A
  rw [W.A_card] at h
  omega

theorem tag_ne (W : C22ActualRankTwentyW1Frame q E) : W.aTag ≠ W.bTag := by
  intro h
  have hMasks : W.A = W.B := congrArg (c22RankTwentySelectedFourierResidues E) h
  have hNum : (8 : ℕ) = 3 := W.A_card.symm.trans ((congrArg Finset.card hMasks).trans W.B_card)
  exact (by decide : (8 : ℕ) ≠ 3) hNum

theorem T_candidates (W : C22ActualRankTwentyW1Frame q E) :
    W.T = {3,7,8,9} ∨ W.T = {3,4,5,9} :=
  W.normalized_cases.elim (fun h => Or.inl h.2) (fun h => Or.inr h.2)

end C22ActualRankTwentyW1Frame

/-- Witness extraction on the supplied original oriented case only.
The smaller coordinate mask and both affine anchors are kept from
the same output-plane quartic receiver. -/
theorem c22Actual_rankTwenty_w1_frame (q : C22ProjectiveRoot) (E : Finset FourierTag22)
    (hLeft : E.toLeft.card = 11) (hRight : E.toRight.card = 11)
    (hRank : (c22PhysicalProjectiveDecone q).centralRank E = 20)
    (hThree : c22RankTwentyFourierMinoritySize E = 3)
    (hFive : c22RankTwentyCoordinateMinoritySize E = 5)
    (hOverlap : (c22RankTwentyOutputKeyMask E 0 ∩ c22RankTwentyOutputKeyMask E 1).card = 1) :
    Nonempty (C22ActualRankTwentyW1Frame q E) := by
  obtain ⟨I⟩ := c22Actual_rankTwenty_localInputTwoPlane q E hLeft hRight hRank
  obtain ⟨O⟩ := I.exists_localOutputTwoPlane hLeft hRight hRank
  obtain ⟨S,t,ht,hT⟩ :=
    O.w1_actual_normalized_minorMask_two_candidates hLeft hRight hRank hThree hFive hOverlap
  obtain ⟨s,ha,hb,_hDegree,_hDetect⟩ := O.w1_output_caps_and_detection S hLeft hRight hRank hThree
  exact ⟨⟨I,O,s,ha,hb,S,t,ht,hT⟩⟩

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
