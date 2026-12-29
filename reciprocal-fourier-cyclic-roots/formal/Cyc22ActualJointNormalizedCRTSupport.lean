module

public import Cyc22ActualMatchedCyclotomic11JointNormalization
public import Cyc22ActualMatchedCyclotomic11SupportDescent

public section

/-! Apply the one actual scalar to the two descended labelled CRT rows. Their integral sum and
difference are the actual normalized channels. Characteristic eleven makes their joint reduction
nonzero, but neither residue row is individually declared live. All support and liveness
readbacks are over the fraction field, before reduction. No moment or rigidity claim. -/

noncomputable section
open scoped BigOperators

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open Legendre.Kary.Signed.Laurent.FourierNewton (fourierEval)

attribute [local instance] c22MatchedCyclotomic11Field
attribute [local instance] Legendre.Kary.Signed.C22PrimeNewton.primeFact

/-- Equality of zero sets on the eleven residues across two coefficient types. -/
@[expose] def C22SamePrimeZeroPattern {A B : Type*} [Zero A] [Zero B]
    (f : ZMod 11 → A) (g : ZMod 11 → B) : Prop :=
  ∀ r, f r = 0 ↔ g r = 0

/-- Common integral normalization with a nonzero reduction in at least one channel. -/
structure C22MatchedJointNormalizedCRT (q : C22ProjectiveRoot)
    (a b : ZMod 11 → C22MatchedCyclotomic11) where
  /-- Nonzero common cyclotomic scale for both residue signals. -/
  scale : C22MatchedCyclotomic11
  scale_ne_zero : scale ≠ 0
  /-- Integral representative of the scaled left signal. -/
  left : ZMod 11 → C22MatchedCyclotomic11Integers
  /-- Integral representative of the scaled right signal. -/
  right : ZMod 11 → C22MatchedCyclotomic11Integers
  left_scaled : ∀ r, algebraMap C22MatchedCyclotomic11Integers
      C22MatchedCyclotomic11 (left r) = scale*a r
  right_scaled : ∀ r, algebraMap C22MatchedCyclotomic11Integers
      C22MatchedCyclotomic11 (right r) = scale*b r
  primitiveChannelResidue : ∃ r,
    c22MatchedCyclotomic11ResidueMap q (left r + right r) ≠ 0 ∨
    c22MatchedCyclotomic11ResidueMap q (left r - right r) ≠ 0

private theorem c22_normalization_channel_residue_nonzero (q : C22ProjectiveRoot)
    (A B : C22MatchedCyclotomic11Integers)
    (h : c22MatchedCyclotomic11ResidueMap q A ≠ 0 ∨ c22MatchedCyclotomic11ResidueMap q B ≠ 0) :
    c22MatchedCyclotomic11ResidueMap q (A+B) ≠ 0 ∨
        c22MatchedCyclotomic11ResidueMap q (A-B) ≠ 0 := by
  classical
  let ρ := c22MatchedCyclotomic11ResidueMap q
  by_contra hn
  have hPlus : ρ (A+B) = 0 := by
    by_contra hh
    exact hn (Or.inl hh)
  have hMinus : ρ (A-B) = 0 := by
    by_contra hh
    exact hn (Or.inr hh)
  rw [map_add] at hPlus
  rw [map_sub] at hMinus
  have h2 : (2 : ZMod 11) * ρ A = 0 := by
    calc
      _ = (ρ A+ρ B)+(ρ A-ρ B) := by ring
      _ = 0 := by rw [hPlus,hMinus,add_zero]
  have hA : ρ A = 0 := (mul_eq_zero.mp h2).resolve_left (by decide)
  have hB : ρ B = 0 := by simpa only [hA,zero_add] using hPlus
  exact h.elim (fun ha => ha hA) (fun hb => hb hB)

theorem c22_exists_matchedJointNormalizedCRT (q : C22ProjectiveRoot)
    (a b : ZMod 11 → C22MatchedCyclotomic11) (hLive : ∃ r, a r ≠ 0 ∨ b r ≠ 0) :
    Nonempty (C22MatchedJointNormalizedCRT q a b) := by
  let x : Sum (ZMod 11) (ZMod 11) → C22MatchedCyclotomic11 := Sum.elim a b
  obtain ⟨r,hr⟩ := hLive
  have hIndex : ∃ i, x i ≠ 0 :=
    hr.elim (fun ha => ⟨Sum.inl r,ha⟩) (fun hb => ⟨Sum.inr r,hb⟩)
  obtain ⟨i,hi⟩ := hIndex
  obtain ⟨scale,hScale,y,hEq,j,hResidue⟩ :=
    c22MatchedCyclotomic11_jointIntegralNormalization q x i hi
  refine ⟨{ scale := scale
            scale_ne_zero := hScale
            left := fun k => y (Sum.inl k)
            right := fun k => y (Sum.inr k)
            left_scaled := fun k => hEq (Sum.inl k)
            right_scaled := fun k => hEq (Sum.inr k)
            primitiveChannelResidue := ?_ }⟩
  rcases j with rLeft | rRight
  · exact ⟨rLeft,c22_normalization_channel_residue_nonzero q _ _ (Or.inl hResidue)⟩
  · exact ⟨rRight,c22_normalization_channel_residue_nonzero q _ _ (Or.inr hResidue)⟩

namespace C22MatchedJointNormalizedCRT

variable {q : C22ProjectiveRoot} {a b : ZMod 11 → C22MatchedCyclotomic11}
  (W : C22MatchedJointNormalizedCRT q a b)

/-- Left integral signal embedded into the cyclotomic field. -/
abbrev leftK (r : ZMod 11) : C22MatchedCyclotomic11 := algebraMap _ _ (W.left r)
/-- Right integral signal embedded into the cyclotomic field. -/
abbrev rightK (r : ZMod 11) : C22MatchedCyclotomic11 := algebraMap _ _ (W.right r)
/-- Sum of the two normalized integral signals. -/
abbrev plusInt (r : ZMod 11) : C22MatchedCyclotomic11Integers := W.left r+W.right r
/-- Difference of the two normalized integral signals. -/
abbrev minusInt (r : ZMod 11) : C22MatchedCyclotomic11Integers := W.left r-W.right r
/-- Normalized integral sum embedded in the cyclotomic field. -/
abbrev plusK (r : ZMod 11) : C22MatchedCyclotomic11 := algebraMap _ _ (W.plusInt r)
/-- Normalized integral difference embedded in the cyclotomic field. -/
abbrev minusK (r : ZMod 11) : C22MatchedCyclotomic11 := algebraMap _ _ (W.minusInt r)

theorem plus_scaled (r : ZMod 11) : W.plusK r = W.scale*(a r+b r) := by
  change algebraMap C22MatchedCyclotomic11Integers C22MatchedCyclotomic11 (W.left r+W.right r) = _
  rw [map_add,W.left_scaled,W.right_scaled,mul_add]

theorem minus_scaled (r : ZMod 11) : W.minusK r = W.scale*(a r-b r) := by
  change algebraMap C22MatchedCyclotomic11Integers C22MatchedCyclotomic11 (W.left r-W.right r) = _
  rw [map_sub,W.left_scaled,W.right_scaled,mul_sub]

private theorem c22_point_zero_iff_of_scale {s x y : C22MatchedCyclotomic11}
    (hs : s ≠ 0) (h : y = s*x) : y = 0 ↔ x = 0 := by
  rw [h]
  exact ⟨fun hx => (mul_eq_zero.mp hx).resolve_left hs,fun hx => by rw [hx,mul_zero]⟩

private theorem c22_fourier_zero_iff_of_scale
    {x y : ZMod 11 → C22MatchedCyclotomic11} {s : C22MatchedCyclotomic11}
    (hs : s ≠ 0) (h : ∀ r, y r = s*x r) (r : ZMod 11) :
    fourierEval c22MatchedCyclotomic11Generator y r = 0 ↔
      fourierEval c22MatchedCyclotomic11Generator x r = 0 := by
  simpa only [fourierEval,mul_comm] using
    (c22_joint_scaled_linear_sum_eq_zero_iff x y
      (fun z => c22MatchedCyclotomic11Generator ^ (r.val*z.val)) s hs h)

theorem exact_field_zero_patterns :
    C22SamePrimeZeroPattern W.leftK a ∧ C22SamePrimeZeroPattern W.rightK b ∧
    C22SamePrimeZeroPattern W.plusK (fun r => a r+b r) ∧
    C22SamePrimeZeroPattern W.minusK (fun r => a r-b r) ∧
    C22SamePrimeZeroPattern (fourierEval c22MatchedCyclotomic11Generator W.plusK)
      (fourierEval c22MatchedCyclotomic11Generator (fun r => a r+b r)) ∧
    C22SamePrimeZeroPattern (fourierEval c22MatchedCyclotomic11Generator W.minusK)
      (fourierEval c22MatchedCyclotomic11Generator (fun r => a r-b r)) :=
  ⟨fun r => c22_point_zero_iff_of_scale W.scale_ne_zero (W.left_scaled r),
    fun r => c22_point_zero_iff_of_scale W.scale_ne_zero (W.right_scaled r),
    fun r => c22_point_zero_iff_of_scale W.scale_ne_zero (W.plus_scaled r),
    fun r => c22_point_zero_iff_of_scale W.scale_ne_zero (W.minus_scaled r),
    c22_fourier_zero_iff_of_scale W.scale_ne_zero W.plus_scaled,
    c22_fourier_zero_iff_of_scale W.scale_ne_zero W.minus_scaled⟩

end C22MatchedJointNormalizedCRT

/-- Read back all four original relation patterns after actual joint
normalization, with original tags and no assertion about residue
support beyond the one primitive channel coordinate in W. -/
theorem c22Actual_relation_exists_jointNormalizedCRT
    (q : C22ProjectiveRoot) (d : FourierTag22 → ℂ)
    (hRel : (∑ i : FourierTag22, d i • (c22PhysicalProjectiveDecone q).form i) = 0)
    (hFourierNZ : ∃ (s : Fin 2) (r : ZMod 11), d (Sum.inr (c22ActualSiteAtCRT s r)) ≠ 0) :
    ∃ a b : ZMod 11 → C22MatchedCyclotomic11,
      ∃ W : C22MatchedJointNormalizedCRT q a b, ∀ r : ZMod 11,
        (W.leftK r = 0 ↔ d (Sum.inr (c22ActualSiteAtCRT 0 r)) = 0) ∧
        (W.rightK r = 0 ↔ d (Sum.inr (c22ActualSiteAtCRT 1 r)) = 0) ∧
        (fourierEval c22MatchedCyclotomic11Generator W.plusK r = 0 ↔
          d (Sum.inl (c22ActualSiteAtCRT 0 r)) = 0) ∧
        (fourierEval c22MatchedCyclotomic11Generator W.minusK r = 0 ↔
          d (Sum.inl (c22ActualSiteAtCRT 1 r)) = 0) := by
  obtain ⟨a,b,hPat⟩ := c22Actual_relation_crtExactFourZeroPatterns_over_matchedCyclotomic11 q d hRel
  obtain ⟨s,r,hNZ⟩ := hFourierNZ
  have hs : s=0 ∨ s=1 := (by decide : ∀ s : Fin 2, s=0 ∨ s=1) s
  have hLive : ∃ r, a r ≠ 0 ∨ b r ≠ 0 := by
    rcases hs with rfl | rfl
    · exact ⟨r,Or.inl fun h => hNZ ((hPat r).1.mp h)⟩
    · exact ⟨r,Or.inr fun h => hNZ ((hPat r).2.1.mp h)⟩
  obtain ⟨W⟩ := c22_exists_matchedJointNormalizedCRT q a b hLive
  obtain ⟨hA,hB,_,_,hPlus,hMinus⟩ := W.exact_field_zero_patterns
  exact ⟨a,b,W,fun k => ⟨(hA k).trans (hPat k).1,(hB k).trans (hPat k).2.1,
    (hPlus k).trans (hPat k).2.2.1,(hMinus k).trans (hPat k).2.2.2⟩⟩

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

end
