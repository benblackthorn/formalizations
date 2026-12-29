module

import Cyc22ZeroRepeatPositiveNonconstantCubic
public import Cyc22ZeroRepeatActualCubicQuarticMoments
public import Cyc22ZeroRepeatActualFrameGradeTwoReadback

public section

open Legendre.Kary.Signed.C22PrimeNewton renaming F → K

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.ConstantRows

open Polynomial Matrix
open scoped BigOperators
open AdjFold.Twelve (opp)
open RF.CyclicRootRoles.At22.ZeroRepeat
open Legendre.Kary.Signed.C22PrimeNewton (primeFact)
attribute [local instance] primeFact

open OmittedFive renaming newton_three → native_newton3

private theorem native_newton2 {S : Finset K} (w : OmittedFive S) (cardS : S.card = 5) :
    w.p2 = -2*w.e2 := by
  have h : w.p2+2*w.e2 = (∑ i, w.t i)^2 := by
    simp only [OmittedFive.p2,OmittedFive.e2,Fin.sum_univ_five]
    ring
  rw [w.sum_zero cardS,zero_pow (by decide : (2 : ℕ) ≠ 0)] at h
  linear_combination h

/-- The third elementary coefficient of the original omitted column list.
No mask enumeration or input q3 equation is used. -/
theorem actual_omitted_e3 (o eps l : K) (hs : eps = 1 ∨ eps = -1)
    (hl : l ∉ level o eps) (w : OmittedFive ((level o eps)ᶜ.erase l)) :
    w.e3 = -(l-o)^3 := by
  let S := (level o eps)ᶜ.erase l
  let b := l-o
  have sz : S.card = 5 := by
    unfold S
    rw [Finset.card_erase_of_mem (Finset.mem_compl.mpr hl),
      Finset.card_compl,level_size o hs,ZMod.card]
  have raw : (∑ x ∈ S, (x-o)) = -b := by
    simpa only [pow_one] using omitted_raw_power o eps l hl 1 (Or.inl rfl)
  have cen : omittedCenter S = o-b/5 := by
    rw [Finset.sum_sub_distrib,Finset.sum_const,sz,nsmul_eq_mul] at raw
    unfold omittedCenter
    have sum : (∑ x ∈ S, x) = 5*o-b := by linear_combination raw
    rw [sum,div_eq_mul_inv,div_eq_mul_inv,
      show (5 : K)⁻¹ = 9 from inv_eq_of_mul_eq_one_right (by decide)]
    have hchar : (5 : K)*9-1=0 := by decide
    linear_combination o*hchar
  have p3 : w.p3 = -3*b^3 := by
    calc
      _ = ∑ x : ↥S, (x.val-omittedCenter S)^3 :=
          Equiv.sum_comp w.listing (fun x => (x.val-omittedCenter S)^3)
      _ = ∑ x ∈ S, (x-omittedCenter S)^3 :=
          Finset.sum_coe_sort S (fun x => (x-omittedCenter S)^3)
      _ = ∑ x ∈ S, ((x-o)+b/5)^3 := by
        rw [cen]
        exact Finset.sum_congr rfl fun _ _ => by ring
      _ = _ := (omitted_centered_powers o eps l hs hl).2
  have rel := native_newton3 w sz
  rw [p3] at rel
  have hchar : (1 : K)-4*3=0 := by decide
  linear_combination (-4 : K)*rel + (w.e3+b^3)*hchar

private theorem pair_square {V : Shore} (w : OppositeFrame V) (i : Fin 3) :
    let N : Fin 3 → K := ![w.x,w.y,w.z]
    let b := pairOmit N i-w.o
    (pairLeft N i-pairRight N i)^2 = w.s^2-4*w.p+2*w.s*b-3*b^2 := by
  fin_cases i <;> simp [pairOmit,pairLeft,pairRight,OppositeFrame.s,OppositeFrame.p] <;> ring

private theorem pair_readbacks {V : Shore} (w : OppositeFrame V)
    (z : Fin 5 → K) (H : Fin 3 → K) (o δ y : K)
    (R : OrderedThreeFrame z H (![w.x,w.y,w.z] : Fin 3 → K) o w.o w.eps) (i : Fin 3) :
    let N : Fin 3 → K := ![w.x,w.y,w.z]
    let b := pairOmit N i-w.o
    R.q₃ δ y i = cubicOmission δ y R.r.e2 R.r.p3 w.s w.p b ∧
    R.q₄ δ y i = quarticOmission δ y R.r.e2 R.r.p3 R.r.e4 w.s w.p b := by
  let N : Fin 3 → K := ![w.x,w.y,w.z]
  let b := pairOmit N i-w.o
  have B₂ : R.b₂ i = -R.r.e2*b^2/2 := by
    unfold OrderedThreeFrame.b₂ OrderedThreeFrame.L
    rw [← R.row_read,← R.col_read i,centered_e2_read,centered_e2_read,
      actual_omitted_e2 _ _ _ R.epsSign (R.omittedOutside i) (R.c i)]
    dsimp [b,N]
    ring
  have B₃ : R.b₃ i = -3*R.r.p3*b^3 := by
    unfold OrderedThreeFrame.b₃ OrderedThreeFrame.L
    rw [← R.row_read,← R.col_read i,centered_e3_read,centered_e3_read,
      actual_omitted_e3 _ _ _ R.epsSign (R.omittedOutside i) (R.c i),
      native_newton3 R.r R.cardR]
    dsimp [b,N]
    have k : (2 : K) = -9 := by decide
    linear_combination (R.r.e3*(pairOmit ![w.x,w.y,w.z] i-w.o)^3)*k
  have hs : (OrderedThreeFrame.h N y i)^2 = y^2*(w.s^2-4*w.p+2*w.s*b-3*b^2) := by
    rw [OrderedThreeFrame.h,mul_pow,pair_square w i]
  have ha : OrderedThreeFrame.a N w.o δ i = δ*b := rfl
  have B₄ : R.b₄ i = -R.r.e4*b^4 := rfl
  change R.q₃ δ y i = cubicOmission δ y R.r.e2 R.r.p3 w.s w.p b ∧
    R.q₄ δ y i = quarticOmission δ y R.r.e2 R.r.p3 R.r.e4 w.s w.p b
  constructor
  · unfold OrderedThreeFrame.q₃ cubicOmission
    rw [B₂,B₃,ha,hs]
    field_simp [(by decide : (2 : K) ≠ 0), (by decide : (3 : K) ≠ 0),
      (by decide : (6 : K) ≠ 0)]
    ring
  · unfold OrderedThreeFrame.q₄ quarticOmission
    rw [B₂,B₃,B₄,ha,show (OrderedThreeFrame.h N y i)^4 =
        ((OrderedThreeFrame.h N y i)^2)^2 by ring,hs]
    dsimp
    field_simp [(by decide : (2 : K) ≠ 0), (by decide : (4 : K) ≠ 0),
      (by decide : (6 : K) ≠ 0), (by decide : (12 : K) ≠ 0),
      (by decide : (24 : K) ≠ 0), (by decide : (120 : K) ≠ 0)]
    ring

/-- Actual grade two supplies A; actual grades three/four and one common
leading scale supply the same original row's p3 and e4. No normalized zero
is a premise: the only coefficient input is the actual paired polynomial. -/
theorem actual_ordered_row_cubic_quartic
    {V : Shore} (hV : V ∈ ConstantColumns.columns)
    (beta : Fin 2) (hb : (keys V beta).card = 5)
    (sep : Disjoint (keys V beta) (keys V (opp beta)))
    (z : Fin 5 → K) (hz : Function.Injective z) (o δ y : K) (hy : y ≠ 0)
    (h : let w := originalOppositeFrame hV; Fin 3 ≃ ↥((keys V w.beta ∪ keys V (opp w.beta))ᶜ))
    (R : let w := originalOppositeFrame hV
      OrderedThreeFrame z (fun i => (h i).val) (![w.x,w.y,w.z] : Fin 3 → K) o w.o w.eps)
    (zero : let w := originalOppositeFrame hV
      ∀ d < 16, (expPairedMainAfter z (fun i => (h i).val) (![w.x,w.y,w.z] : Fin 3 → K)
        (o+δ+y) (o+δ-y)).coeff d = 0) :
    R.r.e2 = δ^2-y^2 ∧ R.r.p2 = 2*(y^2-δ^2) ∧
      3*R.r.p3 = 2*δ*R.r.p2 ∧ R.r.e4 = (δ^2-y^2)*(7*δ^2-5*y^2) := by
  let W := originalOppositeFrame hV
  let N : Fin 3 → K := ![W.x,W.y,W.z]
  have same := (frame_matches_positive_columns hV beta hb).1
  have hsep : Disjoint (keys V W.beta) (keys V (opp W.beta)) := by simpa only [same] using sep
  have hbeta : (keys V W.beta).card = 5 := by simpa only [same] using hb
  obtain ⟨scale,nz,read⟩ := ordered_frame_leading_readback W hsep h z hz o y hy R
  have scale_read (i : Fin 3) : R.w y i = scale*W.keyWeight (pairOmit N i) := by
    have e := congrFun read i
    fin_cases i <;> exact e
  have moment (j : ℕ) : (∑ i, W.keyWeight (pairOmit N i)*(pairOmit N i-W.o)^j) = W.m j :=
    omitted_frame_moment hV W.beta hbeta hsep W.minorityOrder N
      (fun i => (W.minorityOrder_read i).symm) j
  have e2 := actual_ordered_frame_grade_two_bound hV beta hb sep z hz o δ y hy h R zero
  have p2 := native_newton2 R.r R.cardR
  have h2 : W.gradeTwo δ y R.r.e2 = 0 := by
    obtain ⟨m0,m1,_,_,_⟩ := W.moments
    rw [OppositeFrame.gradeTwo,m0,m1,e2]
    ring
  have hw := R.weighted_zeros δ y zero
  have q3 (i : Fin 3) := (pair_readbacks W z (fun k => (h k).val) o δ y R i).1
  have q4 (i : Fin 3) := (pair_readbacks W z (fun k => (h k).val) o δ y R i).2
  have cubic : 3*R.r.p3 = 2*δ*R.r.p2 := by
    apply cubic_from_original_weighted hV δ y R.r.e2 R.r.p2 R.r.p3 scale nz N (R.w y)
      scale_read moment p2 h2
    have hx := hw.2.2.2.1
    simp_rw [q3] at hx
    exact hx
  have quartic : R.r.e4 = (δ^2-y^2)*(7*δ^2-5*y^2) := by
    apply quartic_from_original_weighted hV δ y R.r.e2 R.r.p2 R.r.p3 R.r.e4 scale nz N (R.w y)
      scale_read moment p2 h2 cubic
    have hx := hw.2.2.2.2
    simp_rw [q4] at hx
    exact hx
  exact ⟨e2,by rw [p2,e2]; ring,cubic,quartic⟩

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.ConstantRows
