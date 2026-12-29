module

public import Cyc22ZeroRepeatPositiveExpPairs
public import Cyc22ZeroRepeatNonconstantGradeTwo
public import Cyc22ZeroRepeatOriginalOrderedFrame

import Mathlib.Algebra.BigOperators.Fin

open Legendre.Kary.Signed.C22PrimeNewton renaming F → K

set_option autoImplicit false

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.ConstantRows

open scoped BigOperators Classical
open Legendre.Kary.Signed.Laurent.FourierNewton
open AdjFold.Twelve (opp)
open Legendre.Kary.Signed.C22PrimeNewton (primeFact)
open BandEight.ZeroRepeat (omittedCols positive_zero_repeat_exp_pairs_low_zero)
open RF.CyclicRootRoles.At22.ZeroRepeat
attribute [local instance] primeFact

open RF.CyclicRootRoles.At22.ZeroRepeat renaming listing_card → frame_card

/-- This is the actual grade 13 readback of one raw ordered pair, after
the physical minority midpoint has been determined. -/
theorem pair_grade13
    (C N Z : Finset K) (hC : C.card = 5) (sep : Disjoint C N)
    (Zorder : Fin 5 ≃ ↥Z) (Horder : Fin 3 ≃ ↥(omittedCols C N))
    (i j l y : K) (hy : y ≠ 0) (hi : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l)
    (hN : N = {i,j,l}) (hl : l ∉ C)
    (Lorder : Fin 5 ≃ ↥(Cᶜ.erase l))
    (read : (fun k => (Lorder k).val) = pairedLongLabels (fun k => (Horder k).val) i j) :
    let r : OmittedFive Z := ⟨Zorder⟩
    let rawZ : Fin 5 → K := fun k => (Zorder k).val
    let H : Fin 3 → K := fun k => (Horder k).val
    let oR := omittedCenter Z
    let oC := originalColumnMean C
    let g := 200+oR*(∑ k,H k)
    let scale := -8*y*(Matrix.vandermonde rawZ).det*(Matrix.vandermonde H).det*
      (288 : K)⁻¹ * commonKeyWeight (omittedCols C N) i j l
    let w := scale*physicalOmissionWeight C N l
    let q := r.e2*(-(complementP2 C)/2-(l-oC)^2/2)+(y*(i-j))^2/6
    let P := expPairMainAfter rawZ H (oR+y) (oR-y) i j
    scale ≠ 0 ∧ P.coeff 11 = w ∧ P.coeff 13 = w*(q+g^2/2) := by
  let r : OmittedFive Z := ⟨Zorder⟩
  let L : OmittedFive (Cᶜ.erase l) := ⟨Lorder⟩
  let rawZ : Fin 5 → K := fun k => (Zorder k).val
  let H : Fin 3 → K := fun k => (Horder k).val
  let oR := omittedCenter Z
  let oC := originalColumnMean C
  let oL := omittedCenter (Cᶜ.erase l)
  have zr : r.t = centeredKeys rawZ oR := rfl
  have lr : L.t = centeredKeys (pairedLongLabels H i j) oL := by
    funext k
    change (Lorder k).val-oL = _
    exact congrArg (fun v : K => v-oL) (congrFun read k)
  have Z0 : (∑ k, centeredKeys rawZ oR k) = 0 := by rw [← zr]; exact r.sum_zero (frame_card Zorder)
  have L0 : (∑ k, centeredKeys (pairedLongLabels H i j) oL k) = 0 := by
    rw [← lr]
    exact L.sum_zero (frame_card Lorder)
  have exactGrade := actual_original_pair_grades rawZ H i j l (i+j+l) oR oL oC 0 y
    Z0 L0 (by ring)
  obtain ⟨nz,hw⟩ := centered_physical_main_leading_weight C N sep Horder rawZ
    (fun _ _ e => Zorder.injective (Subtype.ext e)) i j l y oR oL hi hil hjl hN hy
    rfl rfl leading_read
  have eb := (original_omission_p2_e2 C hC l hl L).2
  have g13 := exactGrade.2.2
  change (expPairMainAfter rawZ H (oR+0+y) (oR+0-y) i j).coeff 13 = _ at g13
  erw [hw,← zr,← lr,centered_e2_read,centered_e2_read,eb] at g13
  have p11 := exactGrade.1.trans hw
  refine ⟨nz,?_,?_⟩
  · simp only [add_zero] at p11
    exact p11
  · simp only [add_zero,zero_mul,sub_zero] at g13
    dsimp only
    rw [g13]
    exact congrArg (fun t => _ * t) (add_right_comm _ _ _)

/-- Literal absolute coefficients 11 and 13 at the already known physical
midpoint, with the original set and its actual ordering retained. -/
theorem nonconstant_ordered_grade13
    (C N Z : Finset K) (hC : C.card = 5) (sep : Disjoint C N)
    (Zorder : Fin 5 ≃ ↥Z) (Horder : Fin 3 ≃ ↥(omittedCols C N))
    (n : Fin 3 ≃ ↥N) (y u v : K) (hy : y ≠ 0)
    (affine : ∀ t ∈ N,keyRootValue C t = u*(t-originalColumnMean C)+v)
    (zeros :
      let o := omittedCenter Z
      let P := expPairedMainAfter (fun i => (Zorder i).val) (fun i => (Horder i).val)
        (fun i => (n i).val) (o+y) (o-y)
      P.coeff 11 = 0 ∧ P.coeff 13 = 0) :
    let r : OmittedFive Z := ⟨Zorder⟩
    let s := (∑ k : Fin 3, ((n k).val-originalColumnMean C))
    (r.e2+y^2)*(s*u+v) = (2/3)*s*y^2*u := by
  let nn : Fin 3 → K := fun i => (n i).val
  let x := nn 0
  let b := nn 1
  let z := nn 2
  have inj : Function.Injective nn := fun _ _ e => n.injective (Subtype.ext e)
  have xb : x ≠ b := fun e => (by decide : (0 : Fin 3) ≠ 1) (inj e)
  have xz : x ≠ z := fun e => (by decide : (0 : Fin 3) ≠ 2) (inj e)
  have bz : b ≠ z := fun e => (by decide : (1 : Fin 3) ≠ 2) (inj e)
  have readN : N = {x,b,z} := by
    ext t
    simp only [Finset.mem_insert,Finset.mem_singleton]
    constructor
    · intro ht
      obtain ⟨k,hk⟩ := n.surjective (⟨t,ht⟩ : ↥N)
      have he : nn k = t := congrArg Subtype.val hk
      fin_cases k
      · exact Or.inl he.symm
      · exact Or.inr (Or.inl he.symm)
      · exact Or.inr (Or.inr he.symm)
    · rintro (rfl | rfl | rfl)
      · exact (n 0).property
      · exact (n 1).property
      · exact (n 2).property
  have notC (k : Fin 3) : nn k ∉ C := fun hc =>
    Finset.disjoint_left.mp sep hc (n k).property
  have n1 : N = {x,z,b} := by rw [readN]; ext t; simp [or_comm]
  have n2 : N = {b,z,x} := by rw [readN]; ext t; simp [or_left_comm,or_comm]
  have p0 := pair_grade13 C N Z hC sep Zorder Horder x b z y hy xb xz bz readN (notC 2)
    (exactPairListing sep Horder n 0) (exactPairListing_read sep Horder n 0)
  have p1 := pair_grade13 C N Z hC sep Zorder Horder x z b y hy xz xb bz.symm n1 (notC 1)
    (exactPairListing sep Horder n 1) (exactPairListing_read sep Horder n 1)
  have p2 := pair_grade13 C N Z hC sep Zorder Horder b z x y hy bz xb.symm xz.symm n2 (notC 0)
    (exactPairListing sep Horder n 2) (exactPairListing_read sep Horder n 2)
  dsimp only at p0 p1 p2
  rw [commonKeyWeight_swap_last] at p1
  rw [commonKeyWeight_cycle] at p2
  let r : OmittedFive Z := ⟨Zorder⟩
  let scale := -8*y*(Matrix.vandermonde (fun k => (Zorder k).val)).det*
    (Matrix.vandermonde (fun k => (Horder k).val)).det*(288 : K)⁻¹ *
    commonKeyWeight (omittedCols C N) x b z
  let g := 200+omittedCenter Z*(∑ k : Fin 3,(Horder k).val)
  let o := originalColumnMean C
  let w (l : K) := scale*physicalOmissionWeight C N l
  let Q (i j l : K) := r.e2*(-(complementP2 C)/2-(l-o)^2/2)+(y*(i-j))^2/6
  obtain ⟨h11,h13⟩ := zeros
  have S0 : w z+w b+w x = 0 := by
    simpa [expPairedMainAfter,Polynomial.coeff_add,p0.2.1,p1.2.1,p2.2.1,w,scale,x,b,z,nn] using h11
  have S2 : w z*(Q x b z+g^2/2)+w b*(Q x z b+g^2/2)+w x*(Q b z x+g^2/2) = 0 := by
    simpa [expPairedMainAfter,Polynomial.coeff_add,p0.2.2,p1.2.2,p2.2.2,
      w,scale,Q,g,o,r,x,b,z,nn] using h13
  have clean : w z*Q x b z+w b*Q x z b+w x*Q b z x = 0 := by
    linear_combination S2-(g^2/2)*S0
  have grade := nonconstant_grade_two_relation C N sep x b z u v r.e2 y scale
    xb xz bz readN p0.1 affine clean
  simpa only [Fin.sum_univ_three,nn,x,b,z] using grade

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.ConstantRows
