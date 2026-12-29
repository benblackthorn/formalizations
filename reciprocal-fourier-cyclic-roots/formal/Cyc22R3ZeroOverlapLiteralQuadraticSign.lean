module

public import Cyc22R3ThreeTranslateZeroBound

public section

/-! Reconstruct the actual w=0 sign relation without lifting a modular zero back to
characteristic zero. The two exact original spectral words already agree off one shore and
differ by a sign off the other. An independently normalized integral pair represents a single
common nonzero multiple of those very words. Reduction therefore preserves their already known
signs. The degree-6/2 reduced pair and noncoincidence give the quotient shape at the original
unique missing key. Cancelling its nonzero constant quotient makes the reduced sign
(alpha/beta)*chi. The cast back uses faithfulness only on the two integer signs. No converse
zero detection, changed root, w=1, or replay. -/

noncomputable section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

attribute [local instance] c22MatchedCyclotomic11Field
attribute [local instance] c22MatchedCyclotomic11CharZero
attribute [local instance] Legendre.Kary.Signed.C22PrimeNewton.primeFact

/-- Common scaling and integral representatives of the two spectral signals. -/
structure C22R3IndependentSpectralPair (q : C22ProjectiveRoot)
    (fA fB : ZMod 11 → C22MatchedCyclotomic11) where
  /-- Common nonzero multiplier placing both spectral signals in the integer ring. -/
  scale : C22MatchedCyclotomic11
  scale_ne_zero : scale ≠ 0
  /-- Integral lift of the scaled larger spectral signal. -/
  largeInt : ZMod 11 → C22MatchedCyclotomic11Integers
  /-- Integral lift of the scaled smaller spectral signal. -/
  smallInt : ZMod 11 → C22MatchedCyclotomic11Integers
  large_map : ∀ x, algebraMap C22MatchedCyclotomic11Integers C22MatchedCyclotomic11 (largeInt x) =
    scale * fA x
  small_map : ∀ x, algebraMap C22MatchedCyclotomic11Integers C22MatchedCyclotomic11 (smallInt x) =
    scale * fB x

/-- Equality and opposite equality of the spectral signals off the respective supports. -/
@[expose] def C22R3SpectralSigns {K : Type*} [Ring K] (C D : Finset (ZMod 11))
    (fA fB : ZMod 11 → K) : Prop :=
  (∀ x ∉ D, fA x = fB x) ∧ (∀ x ∉ C, fA x = -fB x)

theorem C22R3SpectralSigns.symm {K : Type*} [Ring K] {C D : Finset (ZMod 11)}
    {a b : ZMod 11 → K} (h : C22R3SpectralSigns C D a b) : C22R3SpectralSigns C D b a :=
  ⟨fun x hx => (h.1 x hx).symm,fun x hx => by rw [h.2 x hx,neg_neg]⟩

theorem c22_r3_reverseNoncoincidence_swap {u v : ZMod 11 → ZMod 11}
    (h : ¬ C22ReducedChannelsCoincident u v) : ¬ C22ReducedChannelsCoincident v u := by
  intro h'
  apply h
  exact h'.elim (fun hEq => Or.inl (fun x => (hEq x).symm))
    (fun hNeg => Or.inr (fun x => by rw [hNeg x,neg_neg]))

/-- The omitted key is recovered in the original eleven-key space. -/
theorem c22_r3_disjoint_fives_unique_missing_key (C D : Finset (ZMod 11))
    (hC : C.card = 5) (hD : D.card = 5) (hDisjoint : Disjoint C D) :
    ∃! m : ZMod 11, C ∪ D = Finset.univ.erase m := by
  classical
  have hSize : ((C ∪ D)ᶜ).card = 1 := by
    rw [Finset.card_compl,ZMod.card,Finset.card_union_of_disjoint hDisjoint,hC,hD]
  obtain ⟨m,hCompl⟩ := Finset.card_eq_one.mp hSize
  have hCover : C ∪ D = Finset.univ.erase m := by
    ext x
    have hm : x ∉ C ∪ D ↔ x = m := by
      rw [← Finset.mem_compl,hCompl,Finset.mem_singleton]
    constructor
    · intro hx
      exact Finset.mem_erase.mpr ⟨fun h => hm.mpr h hx,Finset.mem_univ _⟩
    · intro hx
      by_contra h
      exact (Finset.mem_erase.mp hx).1 (hm.mp h)
  refine ⟨m,hCover,?_⟩
  intro n hn
  by_contra h
  have hIn : n ∈ C ∪ D := by rw [hCover]; exact Finset.mem_erase.mpr ⟨h,Finset.mem_univ _⟩
  have hOut : n ∉ C ∪ D := by rw [hn]; simp
  exact hOut hIn

/-- Mask sign with zero at the missing site and positive sign on the selected set. -/
def c22R3LiteralMaskSign (C : Finset (ZMod 11)) (m x : ZMod 11) : ℤ :=
  if x = m then 0 else if x ∈ C then 1 else -1

private theorem c22_r3_maskSign_pm_one (C : Finset (ZMod 11)) (m x : ZMod 11) (hx : x ≠ m) :
    c22R3LiteralMaskSign C m x = 1 ∨ c22R3LiteralMaskSign C m x = -1 := by
  by_cases h : x ∈ C <;> simp [c22R3LiteralMaskSign,hx,h]

private theorem c22_r3_maskSign_readback {K : Type*} [Ring K] (C D : Finset (ZMod 11))
    (m : ZMod 11) (a b : ZMod 11 → K) (hDisjoint : Disjoint C D)
    (hSign : C22R3SpectralSigns C D a b) (x : ZMod 11) (hx : x ≠ m) :
    a x = (c22R3LiteralMaskSign C m x : K) * b x := by
  by_cases hxC : x ∈ C
  · have hxD : x ∉ D := (Finset.disjoint_left.mp hDisjoint) hxC
    simpa only [c22R3LiteralMaskSign,ite_eq_right hx,ite_eq_left hxC,
      Int.cast_one,one_mul] using hSign.1 x hxD
  · simpa only [c22R3LiteralMaskSign,ite_eq_right hx,ite_eq_right hxC,Int.cast_neg,Int.cast_one,
      neg_one_mul] using hSign.2 x hxC

namespace C22R3IndependentSpectralPair

variable {q : C22ProjectiveRoot} {fA fB : ZMod 11 → C22MatchedCyclotomic11}
  (W : C22R3IndependentSpectralPair q fA fB)

/-- Residue of the larger spectral lift at the chosen prime. -/
abbrev largeReduced (x : ZMod 11) : ZMod 11 := c22MatchedCyclotomic11ResidueMap q (W.largeInt x)
/-- Residue of the smaller spectral lift at the chosen prime. -/
abbrev smallReduced (x : ZMod 11) : ZMod 11 := c22MatchedCyclotomic11ResidueMap q (W.smallInt x)

theorem reducedSigns (C D : Finset (ZMod 11)) (h : C22R3SpectralSigns C D fA fB) :
    C22ReducedChannelSigns C D W.largeReduced W.smallReduced := by
  constructor
  · intro x hx
    have hInt : W.largeInt x = W.smallInt x :=
      NumberField.RingOfIntegers.coe_injective (by rw [W.large_map,W.small_map,h.1 x hx])
    exact congrArg (c22MatchedCyclotomic11ResidueMap q) hInt
  · intro x hx
    have hInt : W.largeInt x = -W.smallInt x :=
      NumberField.RingOfIntegers.coe_injective
          (by rw [map_neg,W.large_map,W.small_map,h.2 x hx,mul_neg])
    change c22MatchedCyclotomic11ResidueMap q (W.largeInt x) =
      -c22MatchedCyclotomic11ResidueMap q (W.smallInt x)
    rw [hInt,map_neg]

/-- Recover the literal integer signs after taking the exact reverse
quotient. This retains both original spectral words, including their
zeros at the actual missing key. -/
theorem literal_shifted_quadraticSign (C D : Finset (ZMod 11)) (m : ZMod 11)
    (hDisjoint : Disjoint C D) (hCover : C ∪ D = Finset.univ.erase m)
    (hSigns : C22R3SpectralSigns C D fA fB)
    (hLarge : C22InReducedPolynomialSpace 6 W.largeReduced)
    (hSmall : C22InReducedPolynomialSpace 2 W.smallReduced)
    (hNot : ¬ C22ReducedChannelsCoincident W.largeReduced W.smallReduced) :
    fA m = 0 ∧ fB m = 0 ∧ ∃ eps : ℤ, (eps = 1 ∨ eps = -1) ∧
      ∀ y ≠ m, fA y = (eps : C22MatchedCyclotomic11) *
        (c22R3QuadraticSign (y-m) : C22MatchedCyclotomic11) * fB y := by
  have hm : m ∉ C ∪ D := by rw [hCover]; simp
  have hmC : m ∉ C := fun h => hm (Finset.mem_union.mpr (Or.inl h))
  have hmD : m ∉ D := fun h => hm (Finset.mem_union.mpr (Or.inr h))
  have hSelf : fB m = -fB m := (hSigns.1 m hmD).symm.trans (hSigns.2 m hmC)
  have hTwice : (2 : C22MatchedCyclotomic11)*fB m = 0 := by
    rw [two_mul]
    calc
      fB m+fB m = -fB m+fB m := congrArg (fun x => x+fB m) hSelf
      _ = 0 := neg_add_cancel _
  have hB0 : fB m = 0 := (mul_eq_zero.mp hTwice).resolve_left (by norm_num)
  have hA0 : fA m = 0 := (hSigns.1 m hmD).trans hB0
  have hReduced := W.reducedSigns C D hSigns
  obtain ⟨A,B,hA,hB,hAR,hBR,lam,hLam,hSq⟩ :=
    c22_r3_reverseReduced_square_moment C D m hDisjoint hCover W.largeReduced W.smallReduced
      hLarge hSmall hReduced hNot
  obtain ⟨alpha,beta,hAlpha,hBeta,hAShape,hBShape,hLamSq,hBetaSq⟩ :=
    c22_r3_zeroOverlap_quotient_shape m A B hA hB lam hLam hSq
  let sigma : ZMod 11 → ZMod 11 := fun x => (c22R3LiteralMaskSign C m x : ZMod 11)
  have hMissing : sigma m = 0 := by simp [sigma,c22R3LiteralMaskSign]
  have hPolySign (x : ZMod 11) (hx : x ≠ m) : A.eval x = sigma x * B.eval x := by
    have h := c22_r3_maskSign_readback C D m W.largeReduced W.smallReduced
      hDisjoint hReduced x hx
    change W.largeReduced x = sigma x * W.smallReduced x at h
    rw [hAR x,hBR x] at h
    apply mul_left_cancel₀ (sub_ne_zero.mpr hx)
    calc
      _ = sigma x * ((x-m)*B.eval x) := h
      _ = _ := by ring
  obtain ⟨hRatio,hCastWord⟩ := c22_r3_quotient_ratio_quadraticSign m A B alpha beta
    hAlpha hBeta hAShape hBShape (hBetaSq.trans hLamSq) sigma hMissing hPolySign
  obtain ⟨eps,hEps,hEpsCast⟩ :
      ∃ e : ℤ, (e = 1 ∨ e = -1) ∧ (e : ZMod 11) = alpha/beta := by
    rcases hRatio with h | h
    · exact ⟨1,Or.inl rfl,by simpa only [Int.cast_one] using h.symm⟩
    · exact ⟨-1,Or.inr rfl,by simpa only [Int.cast_neg,Int.cast_one] using h.symm⟩
  refine ⟨hA0,hB0,eps,hEps,?_⟩
  intro x hx
  have hEChi : eps*c22R3QuadraticSign (x-m) = 1 ∨ eps*c22R3QuadraticSign (x-m) = -1 := by
    rcases hEps with he | he <;>
      rcases c22_r3_quadraticSign_values_of_ne_zero _ (sub_ne_zero.mpr hx) with hc | hc <;>
      norm_num [he,hc]
  have hCast :
      (c22R3LiteralMaskSign C m x : ZMod 11) = ((eps*c22R3QuadraticSign (x-m) : ℤ) : ZMod 11) := by
    change sigma x = _
    rw [hCastWord x,Int.cast_mul,hEpsCast]
  have hInt := c22_int_sign_eq_of_cast_eq _ _
    (c22_r3_maskSign_pm_one C m x hx) hEChi hCast
  rw [c22_r3_maskSign_readback C D m fA fB hDisjoint hSigns x hx,hInt,Int.cast_mul]

end C22R3IndependentSpectralPair

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

end
