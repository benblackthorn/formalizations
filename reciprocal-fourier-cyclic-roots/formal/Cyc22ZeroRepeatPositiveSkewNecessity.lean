module

import Cyc22ZeroRepeatPositiveExpPairs
public import Cyc22SquareFullCounts
public import Cyc22ZeroRepeatSkewNormalizeColumns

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

/-- Both original column images and the original row condition, proved on
one ordered, same-root paired-polynomial receipt at its actual Y midpoint. -/
theorem skew_shapes_of_one_ordered_exp_frame
    (C N Z : Finset K) (hC : C.card = 5) (sep : Disjoint C N)
    (Zorder : Fin 5 ≃ ↥Z) (Horder : Fin 3 ≃ ↥(omittedCols C N)) (n : Fin 3 ≃ ↥N)
    (y u v : K) (hy : y ≠ 0) (hu : u ≠ 0)
    (affine : ∀ x ∈ N,keyRootValue C x = u*(x-originalColumnMean C)+v)
    (zero :
      let o := omittedCenter Z
      ∀ d < 16, (expPairedMainAfter (fun i => (Zorder i).val) (fun i => (Horder i).val)
        (fun i => (n i).val) (o+y) (o-y)).coeff d = 0) :
    ∃ (t : Fin 3) (m : K), m ≠ 0 ∧
      C = (skewCChart t).image (fun x => originalColumnMean C+m*x) ∧
      N = (skewNChart t).image (fun x => originalColumnMean C+m*x) ∧
      Z = standardSkewRow.image (fun x => omittedCenter Z+(y/skewHalfGap t)*x) := by
  obtain ⟨t,m,hm,cRead,nRead,uRead,vRead,sRead,pRead,qRead⟩ :=
    skew_normalize_original_columns C N hC sep n u v hu affine
  refine ⟨t,m,hm,cRead,nRead,?_⟩
  exact skew_rows_of_one_ordered_exp_frame C N Z hC sep Zorder Horder n t m y u v hm hy affine
    uRead vRead (by simpa only [Fin.sum_univ_three] using sRead) pRead qRead zero

theorem positive_zero_repeat_nonconstant_skew_shapes_with_sizes
    (q : C22ProjectiveRoot) {U V : Shore} (pos : (U,V) ∈ positiveSites q 8 8)
    (u6 : majority U = 6) (v5 : majority V = 5) (noRepeat : doubles V = 0) :
    ∃ a beta : Fin 2,
      let C := keys V beta
      let N := keys V (opp beta)
      let Z := (keys U a)ᶜ
      C.card = 5 ∧ N.card = 3 ∧ Disjoint C N ∧
      ((¬ ∃ v : K, ∀ t ∈ N, keyRootValue C t = v) →
      ∃ (t : Fin 3) (m y : K), m ≠ 0 ∧ y ≠ 0 ∧
        C = (skewCChart t).image (fun x => originalColumnMean C+m*x) ∧
        N = (skewNChart t).image (fun x => originalColumnMean C+m*x) ∧
        Z = standardSkewRow.image (fun x => omittedCenter Z+(y/skewHalfGap t)*x) ∧
        keys U (opp a) = {omittedCenter Z+y,omittedCenter Z-y}) := by
  classical
  obtain ⟨a,beta,_,_,hC,hNcard,sep,_,Zorder,Horder,n,Y,van⟩ :=
    positive_zero_repeat_exp_pairs_low_zero q pos u6 v5 noRepeat
  let C := keys V beta
  let N := keys V (opp beta)
  let Z := (keys U a)ᶜ
  let rv : Fin 5 → K := fun k => (Zorder k).val
  let nn : Fin 3 → K := fun k => (n k).val
  let x := nn 0
  let b := nn 1
  let z := nn 2
  let y := ((Y 0).val-(Y 1).val)/2
  let o := omittedCenter Z
  let δ := ((Y 0).val+(Y 1).val)/2-o
  refine ⟨a,beta,hC,hNcard,sep,?_⟩
  intro nc
  have ri : Function.Injective rv := fun _ _ e => Zorder.injective (Subtype.ext e)
  have ni : Function.Injective nn := fun _ _ e => n.injective (Subtype.ext e)
  have xb : x ≠ b := fun e => (by decide : (0 : Fin 3) ≠ 1) (ni e)
  have xz : x ≠ z := fun e => (by decide : (0 : Fin 3) ≠ 2) (ni e)
  have bz : b ≠ z := fun e => (by decide : (1 : Fin 3) ≠ 2) (ni e)
  have hN : N = {x,b,z} := by
    ext t
    simp only [Finset.mem_insert,Finset.mem_singleton]
    constructor
    · intro ht
      obtain ⟨k,hk⟩ := n.surjective (⟨t,ht⟩ : ↥N)
      have e : nn k = t := congrArg Subtype.val hk
      fin_cases k
      · exact Or.inl e.symm
      · exact Or.inr (Or.inl e.symm)
      · exact Or.inr (Or.inr e.symm)
    · rintro (rfl | rfl | rfl)
      · exact (n 0).property
      · exact (n 1).property
      · exact (n 2).property
  have y0 : y ≠ 0 := by
    apply div_ne_zero _ (by decide)
    intro e
    exact (by decide : (0 : Fin 2) ≠ 1) (Y.injective (Subtype.ext (sub_eq_zero.mp e)))
  have om : fiveMean rv = o := by
    unfold fiveMean o omittedCenter
    congr 1
    exact (Zorder.sum_comp (fun t : ↥Z => t.val)).trans (Finset.sum_coe_sort Z (fun x => x))
  have yLeft : (Y 0).val = o+δ+y := by
    dsimp [δ,y]
    field_simp [(by decide : (2 : K) ≠ 0)]
    ring
  have yRight : (Y 1).val = o+δ-y := by
    dsimp [δ,y]
    field_simp [(by decide : (2 : K) ≠ 0)]
    ring
  have Nread : nn = (![x,b,z] : Fin 3 → K) := by
    funext i
    fin_cases i <;> rfl
  have k11 := van 11 (by decide)
  have k12 := van 12 (by decide)
  change (expPairedMainAfter rv (fun i => (Horder i).val) nn (Y 0).val (Y 1).val).coeff 11=0 at k11
  change (expPairedMainAfter rv (fun i => (Horder i).val) nn (Y 0).val (Y 1).val).coeff 12=0 at k12
  have zeros12 :
      let P := expPairedMainAfter rv (fun i => (Horder i).val) (![x,b,z] : Fin 3 → K)
        (fiveMean rv+δ+y) (fiveMean rv+δ-y)
      P.coeff 11=0 ∧ P.coeff 12=0 := by
    dsimp only
    rw [om,← Nread,← yLeft,← yRight]
    exact ⟨k11,k12⟩
  obtain ⟨mid,u,v,un,lin⟩ := nonconstant_cut_of_ordered_exp_pairs C N sep Horder rv ri
    x b z (originalColumnMean C) δ y y0 xb xz bz hN nc zeros12
  let vC := v+u*originalColumnMean C
  have affine (t : K) (ht : t ∈ N) :
      keyRootValue C t = u*(t-originalColumnMean C)+vC := by
    rw [lin t ht]
    dsimp [vC]
    ring
  have actualZeros :
      ∀ d < 16, (expPairedMainAfter rv (fun i => (Horder i).val) nn
        (o+y) (o-y)).coeff d = 0 := by
    intro d hd
    rw [mid,add_zero] at yLeft yRight
    rw [← yLeft,← yRight]
    exact van d hd
  obtain ⟨t,m,hm,cRead,nRead,rowRead⟩ :=
    skew_shapes_of_one_ordered_exp_frame C N Z hC sep Zorder Horder n y u vC
      y0 un affine actualZeros
  have Yread : keys U (opp a) = {o+y,o-y} := by
    rw [mid,add_zero] at yLeft yRight
    ext x
    simp only [Finset.mem_insert,Finset.mem_singleton]
    constructor
    · intro hx
      obtain ⟨i,hi⟩ := Y.surjective (⟨x,hx⟩ : ↥(keys U (opp a)))
      have read : (Y i).val = x := congrArg Subtype.val hi
      fin_cases i
      · exact Or.inl (read.symm.trans yLeft)
      · exact Or.inr (read.symm.trans yRight)
    · rintro (rfl | rfl)
      · rw [← yLeft]; exact (Y 0).property
      · rw [← yRight]; exact (Y 1).property
  exact ⟨t,m,y,hm,y0,cRead,nRead,rowRead,Yread⟩

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.ConstantRows
