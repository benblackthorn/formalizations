module

import Cyc22BandEightOneRepeatB3Restored
public import Cyc22BandEightConstantBranchPartition
public import Cyc22BandEightSkewNecessaryMaskMembership
public import Cyc22ZeroRepeatPositiveSkewNecessity

import Mathlib.Data.Fintype.Sets

open Legendre.Kary.Signed.C22PrimeNewton renaming F → K
open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
  renaming parity_cases → bits

set_option autoImplicit false

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.ConstantRows

open scoped Classical
open Legendre.Kary.Signed.Laurent.FourierNewton
open AdjFold.Twelve (opp opp_ne)
open Legendre.Kary.Signed.C22PrimeNewton (primeFact)
attribute [local instance] primeFact

attribute [local irreducible] skewNecessaryMasks ConstantColumns.columns

/-- A positive nonconstant physical square is a member of the original
labelled G/H/J candidate family. This implication does not assume rank
or positivity of any constructed candidate. -/
theorem positive_nonconstant_columns_mem_skew
    (q : C22ProjectiveRoot) {U V : Shore} (pos : (U,V) ∈ positiveSites q 8 8)
    (u6 : majority U = 6) (v5 : majority V = 5) (noRepeat : doubles V = 0)
    (nonconstant : V ∉ ConstantColumns.columns) :
    (U,V) ∈ skewNecessaryMasks := by
  obtain ⟨a,beta,hC,hN,sep,shape⟩ :=
    positive_zero_repeat_nonconstant_skew_shapes_with_sizes q pos u6 v5 noRepeat
  have nf : ¬ constantRemainderOn (keys V beta) (keys V (opp beta)) :=
    fun h => nonconstant ((original_constant_remainder_iff_columns beta hC hN sep).mp h)
  obtain ⟨t,m,y,hm,hy,cRead,nRead,rowRead,Yread⟩ := shape nf
  let gap := skewHalfGap t
  have gapNZ : gap ≠ 0 := (by decide : ∀ t : Fin 3, skewHalfGap t ≠ 0) t
  exact mem_skewNecessaryMasks_of_original_shapes a beta t (omittedCenter ((keys U a)ᶜ))
    (originalColumnMean (keys V beta)) (y/gap) m (div_ne_zero hy gapNZ) hm
    cRead nRead rowRead (by unfold skewRowY; rw [div_mul_cancel₀ _ gapNZ]; exact Yread)

open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.OneRepeat
  renaming twoSizes → oriented_card_major

private theorem oriented_doubles_zero (V : Shore) (e : Fin 2)
    (sep : Disjoint (keys V e) (keys V (opp e))) : doubles V = 0 := by
  have empty : keys V e ∩ keys V (opp e) = ∅ := by
    ext x
    simp only [Finset.mem_inter,Finset.notMem_empty,iff_false]
    exact fun h => Finset.disjoint_left.mp sep h.1 h.2
  rcases bits e with rfl | rfl
  · rw [show opp (0 : Fin 2) = 1 by decide] at empty
    rw [← key_inter V,empty,Finset.card_empty]
  · rw [show opp (1 : Fin 2) = 0 by decide,Finset.inter_comm] at empty
    rw [← key_inter V,empty,Finset.card_empty]

/-- The candidate masks are exactly in the structural (6,5), column
no-repeat sector and have nonconstant columns, before any positivity
proof. The scalar disjointness is on the actual three chart pairs only. -/
theorem skewNecessaryMasks_structure {U V : Shore} (p : (U,V) ∈ skewNecessaryMasks) :
    majority U = 6 ∧ majority V = 5 ∧ doubles V = 0 ∧ V ∉ ConstantColumns.columns := by
  rw [skewNecessaryMasks,mem_image_univ_iff_mem_range,Set.mem_range] at p
  obtain ⟨⟨⟨t,beta,oC,m⟩,a,oR,j⟩,pair⟩ := p
  have eU : skewRowShore t (a,oR,j)=U := congrArg Prod.fst pair
  have eV : skewColumnShore (t,beta,oC,m)=V := congrArg Prod.snd pair
  let C := keys V beta
  let N := keys V (opp beta)
  let r := canonicalSkewStep j
  let f : K → K := fun x => oC+m.val*x
  have fi : Function.Injective f := fun _ _ e => mul_left_cancel₀ m.property (add_left_cancel e)
  have Cread : C = (skewCChart t).image f := by
    change keys V beta = _
    rw [← eV,skewColumn_major_read,skewColumnMajor]
  have Nread : N = (skewNChart t).image f := by
    change keys V (opp beta) = _
    rw [← eV,skewColumn_minor_read _ _ _ _ _ (opp_ne beta),skewColumnMinor]
  have Zread : keys U a = (skewRowOmit oR r)ᶜ := by rw [← eU,skewRow_major_read]
  have Yread : keys U (opp a) = skewRowY t oR r := by
    rw [← eU,skewRow_minor_read _ _ _ _ _ (opp_ne a)]
  have c5 : (skewCChart t).card = 5 := (by decide : ∀ t : Fin 3,(skewCChart t).card=5) t
  have n3 : (skewNChart t).card = 3 := (by decide : ∀ t : Fin 3,(skewNChart t).card=3) t
  have physC : C.card = 5 := by rw [Cread,Finset.card_image_of_injective _ fi,c5]
  have physN : N.card = 3 := by rw [Nread,Finset.card_image_of_injective _ fi,n3]
  have physX : (keys U a).card = 6 := by
    have inj : Function.Injective (fun x : K => oR+r*x) :=
      fun _ _ e => mul_left_cancel₀ (canonicalSkewStep_nonzero j) (add_left_cancel e)
    rw [Zread,Finset.card_compl,skewRowOmit,Finset.card_image_of_injective _ inj,ZMod.card,
      show standardSkewRow.card = 5 by decide]
  have physY : (keys U (opp a)).card = 2 := by
    have gapNZ : r*skewHalfGap t ≠ 0 := mul_ne_zero (canonicalSkewStep_nonzero j)
      ((by decide : ∀ t : Fin 3,skewHalfGap t ≠ 0) t)
    have eq : oR+r*skewHalfGap t ≠ oR-r*skewHalfGap t := by
      intro h
      have zero : (2 : K)*(r*skewHalfGap t)=0 := by
        linear_combination h
      exact gapNZ ((mul_eq_zero.mp zero).resolve_left (by decide))
    rw [Yread,skewRowY,Finset.card_insert_of_notMem (by simpa using eq),Finset.card_singleton]
  have rawSep : Disjoint (skewCChart t) (skewNChart t) :=
    (by decide : ∀ t : Fin 3,Disjoint (skewCChart t) (skewNChart t)) t
  have sep : Disjoint C N := by
    rw [Cread,Nread]
    apply Finset.disjoint_left.mpr
    intro w hwC hwN
    obtain ⟨x,hx,ex⟩ := Finset.mem_image.mp hwC
    obtain ⟨y,hy,ey⟩ := Finset.mem_image.mp hwN
    exact Finset.disjoint_left.mp rawSep hx ((fi (ex.trans ey.symm)).symm ▸ hy)
  have ⟨_,v5⟩ := oriented_card_major V beta 5 3 physC physN (by decide)
  refine ⟨(oriented_card_major U a 6 2 physX physY (by decide)).2,v5,
    oriented_doubles_zero V beta sep,?_⟩
  intro col
  obtain ⟨c,all⟩ := (original_constant_remainder_iff_columns beta physC physN sep).mpr col
  have cn : constantRemainderOn (skewCChart t) (skewNChart t) := by
    refine ⟨c/m.val^5,?_⟩
    intro x hx
    have fx : f x ∈ N := by rw [Nread]; exact Finset.mem_image_of_mem f hx
    have e := affine_key_product (skewCChart t) m.val oC x m.property
    change keyRootValue ((skewCChart t).image f) (f x) = _ at e
    rw [← Cread,c5,all (f x) fx] at e
    apply (eq_div_iff (pow_ne_zero 5 m.property)).mpr
    rw [mul_comm]
    exact e.symm
  let k : Fin 6 := ⟨t.val+2,Nat.lt_trans (Nat.add_lt_add_right t.isLt 2) (by decide)⟩
  have bb : skewNChart t ∈ (centeredColumnChart k)ᶜ.powersetCard 3 :=
    Finset.mem_powersetCard.mpr ⟨fun _ hx => Finset.mem_compl.mpr
      (fun hc => Finset.disjoint_left.mp rawSep hc hx),n3⟩
  have impossible := ((normalized_constant_column_cut k ⟨_,bb⟩).mp cn).1
  exact ((by decide : ∀ t : Fin 3, (⟨t.val+2,Nat.lt_trans (Nat.add_lt_add_right t.isLt 2)
    (by decide)⟩ : Fin 6) ≠ 5) t) impossible

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.ConstantRows
