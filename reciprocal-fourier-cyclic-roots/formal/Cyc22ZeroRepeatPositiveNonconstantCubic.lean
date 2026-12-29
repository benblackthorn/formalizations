module

public import Cyc22ZeroRepeatPositiveNonconstantGradeTwo
public import Cyc22ZeroRepeatNonconstantCubicMoments
public import Cyc22ZeroRepeatPhysicalPairCubic

open Legendre.Kary.Signed.C22PrimeNewton renaming F → K
open RF.CyclicRootRoles.At22.ZeroRepeat renaming listing_card → frame_card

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

theorem centered_e3_read {S : Finset K} (u : OmittedFive S) : centeredE3 u.t = u.e3 := by
  unfold centeredE3 OmittedFive.e3
  ring

theorem pair_grade14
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
    let f := complementP3 C+5*(l-oC)*complementP2 C-3*(l-oC)^3
    let P := expPairMainAfter rawZ H (oR+y) (oR-y) i j
    P.coeff 14 = w*(r.p3*f+g*q+g^3/6) := by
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
  have g14 := actual_original_pair_cubic rawZ H i j l (i+j+l) oR oL oC 0 y Z0 L0 (by ring)
  obtain ⟨_,hw⟩ := centered_physical_main_leading_weight C N sep Horder rawZ
    (fun _ _ e => Zorder.injective (Subtype.ext e)) i j l y oR oL hi hil hjl hN hy
    rfl rfl leading_read
  have a : (-2 : K)*r.e3*L.e3 = r.p3*L.p3 := by
    rw [r.newton_three (frame_card Zorder),L.newton_three (frame_card Lorder)]
    have hchar : (-11 : K)=0 := by decide
    linear_combination (r.e3*L.e3)*hchar
  dsimp only at g14
  erw [hw] at g14
  rw [← zr,← lr,centered_e2_read,centered_e2_read,centered_e3_read,centered_e3_read] at g14
  rw [a,
    (original_omission_p2_e2 C hC l hl L).2,original_omission_p3 C hC l hl L] at g14
  simp only [zero_mul,sub_zero,add_zero] at g14
  dsimp only
  rw [g14]
  dsimp only [omittedCols,physicalOmissionWeight,H,oR,rawZ,r]
  congr 1
  ring

theorem nonconstant_ordered_grade14
    (C N Z : Finset K) (hC : C.card = 5) (sep : Disjoint C N)
    (Zorder : Fin 5 ≃ ↥Z) (Horder : Fin 3 ≃ ↥(omittedCols C N))
    (n : Fin 3 ≃ ↥N) (y u v : K) (hy : y ≠ 0)
    (affine : ∀ t ∈ N,keyRootValue C t = u*(t-originalColumnMean C)+v)
    (zeros :
      let o := omittedCenter Z
      let P := expPairedMainAfter (fun i => (Zorder i).val) (fun i => (Horder i).val)
        (fun i => (n i).val) (o+y) (o-y)
      P.coeff 11 = 0 ∧ P.coeff 13 = 0 ∧ P.coeff 14 = 0) :
    let r : OmittedFive Z := ⟨Zorder⟩
    let a := (n 0).val-originalColumnMean C
    let b := (n 1).val-originalColumnMean C
    let c := (n 2).val-originalColumnMean C
    let s := a+b+c
    let p := a*b+a*c+b*c
    r.p3*(5*complementP2 C*u-3*((s^2-p)*u+s*v)) = 0 := by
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
  have c0 := pair_grade14 C N Z hC sep Zorder Horder x b z y hy xb xz bz readN (notC 2)
    (exactPairListing sep Horder n 0) (exactPairListing_read sep Horder n 0)
  have c1 := pair_grade14 C N Z hC sep Zorder Horder x z b y hy xz xb bz.symm n1 (notC 1)
    (exactPairListing sep Horder n 1) (exactPairListing_read sep Horder n 1)
  have c2 := pair_grade14 C N Z hC sep Zorder Horder b z x y hy bz xb.symm xz.symm n2 (notC 0)
    (exactPairListing sep Horder n 2) (exactPairListing_read sep Horder n 2)
  dsimp only at c0 c1 c2
  rw [commonKeyWeight_swap_last] at c1
  rw [commonKeyWeight_cycle] at c2
  let r : OmittedFive Z := ⟨Zorder⟩
  let scale := -8*y*(Matrix.vandermonde (fun k => (Zorder k).val)).det*
    (Matrix.vandermonde (fun k => (Horder k).val)).det*(288 : K)⁻¹ *
    commonKeyWeight (omittedCols C N) x b z
  let g := 200+omittedCenter Z*(∑ k : Fin 3,(Horder k).val)
  let o := originalColumnMean C
  let w (l : K) := scale*physicalOmissionWeight C N l
  let Q (i j l : K) := r.e2*(-(complementP2 C)/2-(l-o)^2/2)+(y*(i-j))^2/6
  obtain ⟨h11,h13,h14⟩ := zeros
  have S0 : w z+w b+w x = 0 := by
    simpa [expPairedMainAfter,Polynomial.coeff_add,p0.2.1,p1.2.1,p2.2.1,w,scale,x,b,z,nn] using h11
  have S2 : w z*(Q x b z+g^2/2)+w b*(Q x z b+g^2/2)+w x*(Q b z x+g^2/2) = 0 := by
    simpa [expPairedMainAfter,Polynomial.coeff_add,p0.2.2,p1.2.2,p2.2.2,
      w,scale,Q,g,o,r,x,b,z,nn] using h13
  let R (l : K) := complementP3 C+5*(l-o)*complementP2 C-3*(l-o)^3
  have S3 : w z*(r.p3*R z+g*Q x b z+g^3/6)+
      w b*(r.p3*R b+g*Q x z b+g^3/6)+w x*(r.p3*R x+g*Q b z x+g^3/6) = 0 := by
    simpa [expPairedMainAfter,Polynomial.coeff_add,c0,c1,c2,w,scale,Q,R,g,o,r,x,b,z,nn] using h14
  have clean : scale*r.p3*(physicalOmissionWeight C N x*R x+
      physicalOmissionWeight C N b*R b+physicalOmissionWeight C N z*R z) = 0 := by
    dsimp only [w] at S0 S2 S3
    linear_combination S3-g*S2+(g^3/2-g^3/6)*S0
  exact nonconstant_cubic_moment_obstruction C N sep x b z u v r.p3 scale
    xb xz bz readN p0.1 affine clean

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.ConstantRows
