module

public import Cyc22BandEightOneRepeatPhysicalSufficiency
public import Cyc22BandEightOneRepeatNestedSufficiency
public import Cyc22BandEightOneRepeatAffineRoot
public import Cyc22BandEightOneRepeatNormalizedShape
public import Cyc22TwelvePairIndex
public import Cyc22SquareKeys

public section

open Legendre.Kary.Signed.C22PrimeNewton renaming F → K
open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
  renaming parity_cases → bits

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.OneRepeat

open Polynomial
open AdjFold.Twelve (opp opp_ne)
open AdjFold.Twelve.DoubleIndex (material slices)
open ZeroRepeat (omittedCols inverseEvaluationRoot)
open scoped Classical

attribute [local instance] Legendre.Kary.Signed.C22PrimeNewton.primeFact

noncomputable section

/-- The two actual signed quotient charts, not one chart counted twice.
Their physical repeated residues are c+4d and c+7d. -/
@[expose] def oneRepeatB3Z : Finset K := {0,1,4,7,10}
/-- Distinguished repeated key four or seven for the two B3 cases. -/
@[expose] def oneRepeatB3h (t : Fin 2) : K := if t=0 then 4 else 7
/-- Four complementary keys in each B3 case. -/
@[expose] def oneRepeatB3H (t : Fin 2) : Finset K :=
  if t=0 then {2,3,5,6} else {5,6,8,9}
/-- Normalized endpoints enlarged by the repeated B3 key. -/
@[expose] def oneRepeatB3N (t : Fin 2) : Finset K := insert (oneRepeatB3h t) normalizedEndpoints
/-- Repeated B3 key together with the unused complementary residues. -/
@[expose] def oneRepeatB3C (t : Fin 2) : Finset K :=
  insert (oneRepeatB3h t) ((oneRepeatB3H t ∪ oneRepeatB3N t)ᶜ)

/-- Row mask on the two B3 parity layers. -/
@[expose] def oneRepeatB3Row (α : Fin 2) (δ y : K) : Shore :=
  material fun b =>
    (if b=α then oneRepeatB3Zᶜ else normalizedEndpoints).image (fun x => δ+y*x)

/-- Column mask on the two B3 parity layers. -/
@[expose] def oneRepeatB3Column (t β : Fin 2) (c d : K) : Shore :=
  material fun b =>
    (if b=β then oneRepeatB3C t else oneRepeatB3N t).image (fun v => c+d*v)

private theorem affineComplement (f : K ≃ K) (S : Finset K) :
    (S.image f)ᶜ = Sᶜ.image f := by
  ext x
  obtain ⟨u,rfl⟩ := f.surjective x
  simp only [Finset.mem_compl,Finset.mem_image]
  constructor
  · intro hx
    exact ⟨u,fun h => hx ⟨u,h,rfl⟩,rfl⟩
  · rintro ⟨v,hv,ve⟩ ⟨w,hw,we⟩
    exact hv ((f.injective (we.trans ve.symm)) ▸ hw)

private theorem affineInter (f : K ≃ K) (S T : Finset K) :
    S.image f ∩ T.image f = (S∩T).image f := by
  ext x
  simp only [Finset.mem_inter,Finset.mem_image]
  constructor
  · rintro ⟨⟨u,hu,ue⟩,v,hv,ve⟩
    have e := f.injective (ve.trans ue.symm)
    exact ⟨u,⟨hu,e ▸ hv⟩,ue⟩
  · rintro ⟨u,⟨hu,hv⟩,ue⟩
    exact ⟨⟨u,hu,ue⟩,u,hv,ue⟩

private theorem affineErase (f : K ≃ K) (S : Finset K) (h : K) :
    (S.image f).erase (f h) = (S.erase h).image f := by
  ext x
  simp only [Finset.mem_erase,Finset.mem_image]
  constructor
  · rintro ⟨away,v,hv,rfl⟩
    exact ⟨v,⟨fun e => away (congrArg f e),hv⟩,rfl⟩
  · rintro ⟨v,⟨away,hv⟩,rfl⟩
    exact ⟨fun e => away (f.injective e),v,hv,rfl⟩

private theorem affineOmit (f : K ≃ K) (S T : Finset K) :
    omittedCols (S.image f) (T.image f) = (omittedCols S T).image f := by
  change (S.image f ∪ T.image f)ᶜ = (S∪T)ᶜ.image f
  rw [← Finset.image_union,affineComplement]

private def affineImageOrder (f : K ≃ K) (S : Finset K) : ↥S ≃ ↥(S.image f) := by
  let toImage : ↥S → ↥(S.image f) := fun u =>
    ⟨f u.val,Finset.mem_image.mpr ⟨u.val,u.property,rfl⟩⟩
  refine Equiv.ofBijective toImage ⟨?_,?_⟩
  · intro a b eq
    exact Subtype.ext (f.injective (congrArg Subtype.val eq))
  · intro u
    obtain ⟨v,hv,ev⟩ := Finset.mem_image.mp u.property
    exact ⟨⟨v,hv⟩,Subtype.ext ev⟩

private theorem castOrder_value {n : ℕ} {P Q : Finset K} (e : P=Q)
    (u : Fin n ≃ ↥Q) (i : Fin n) : ((e.symm ▸ u : Fin n ≃ ↥P) i).val=(u i).val := by
  subst P
  rfl

private def literalOrder {n : ℕ} (S : Finset K) (v : Fin n → K)
    (hv : ∀ i,v i ∈ S) (hb : Function.Bijective (fun i => (⟨v i,hv i⟩ : ↥S))) :
    Fin n ≃ ↥S := Equiv.ofBijective _ hb

private def b3z : Fin 5 ≃ ↥oneRepeatB3Z :=
  literalOrder oneRepeatB3Z ![0,1,4,7,10] (by decide)
    (by unfold Function.Bijective Function.Injective Function.Surjective; decide)

private def b3a (t : Fin 2) : Fin 4 ≃ ↥(oneRepeatB3H t) :=
  match t with
  | 0 => literalOrder (oneRepeatB3H 0) ![2,3,5,6] (by decide)
      (by unfold Function.Bijective Function.Injective Function.Surjective; decide)
  | 1 => literalOrder (oneRepeatB3H 1) ![5,6,8,9] (by decide)
      (by unfold Function.Bijective Function.Injective Function.Surjective; decide)

private theorem b3raw (q : C22ProjectiveRoot) (t : Fin 2) :
    aeval (inverseEvaluationRoot q)
      (integralBordered (oneRepeatB3N t) (oneRepeatB3h t) (-1) 1 b3z (b3a t)).det=0 := by
  fin_cases t
  · exact normalized_B3_h4_integral_zero q b3z (b3a 0) rfl rfl
  · exact normalized_B3_h7_integral_zero q b3z (b3a 1) rfl rfl

private theorem b3sizes (t : Fin 2) :
    (oneRepeatB3Zᶜ : Finset K).card=6 ∧ normalizedEndpoints.card=2 ∧
      (oneRepeatB3C t).card=5 ∧ (oneRepeatB3N t).card=3 :=
  (by decide : ∀ u : Fin 2, (oneRepeatB3Zᶜ : Finset K).card=6 ∧ normalizedEndpoints.card=2 ∧
      (oneRepeatB3C u).card=5 ∧ (oneRepeatB3N u).card=3) t

private theorem b3inter (t : Fin 2) :
    oneRepeatB3C t ∩ oneRepeatB3N t={oneRepeatB3h t} := by
  fin_cases t <;> decide

private theorem b3omitted (t : Fin 2) :
    omittedCols (oneRepeatB3C t) (oneRepeatB3N t)=oneRepeatB3H t := by
  fin_cases t <;> decide

private theorem b3erase (t : Fin 2) :
    (oneRepeatB3N t).erase (oneRepeatB3h t)={-1,1} := by
  fin_cases t <;> decide

theorem twoSizes (U : Shore) (b : Fin 2) (m n : ℕ)
    (bm : (keys U b).card=m) (bn : (keys U (opp b)).card=n) (le : n≤m) :
    U.card=m+n ∧ majority U=m := by
  rcases bits b with rfl | rfl
  · rw [show opp (0 : Fin 2)=1 by decide] at bn
    rw [← key_total U,← key_majority U,bm,bn,max_eq_left le]
    exact ⟨rfl,rfl⟩
  · rw [show opp (1 : Fin 2)=0 by decide] at bn
    rw [← key_total U,← key_majority U,bm,bn,max_eq_right le,Nat.add_comm]
    exact ⟨rfl,rfl⟩

private theorem twoDouble (U : Shore) (b : Fin 2) :
    doubles U=(keys U b ∩ keys U (opp b)).card := by
  rcases bits b with rfl | rfl
  · rw [show opp (0 : Fin 2)=1 by decide,key_inter]
  · rw [show opp (1 : Fin 2)=0 by decide,Finset.inter_comm,key_inter]

/-- Independent affine restoration of the actual majority and short row layers. -/
@[expose] def oneRepeatRestoredRow (Z : Finset K) (α : Fin 2) (δ y : K) : Shore :=
  material fun b =>
    (if b=α then Zᶜ else normalizedEndpoints).image (fun x => δ+y*x)

/-- Independent affine restoration of the original two column layers. -/
@[expose] def oneRepeatRestoredColumn (C N : Finset K) (β : Fin 2) (c d : K) : Shore :=
  material fun b =>
    (if b=β then C else N).image (fun v => c+d*v)

/-- Both-order lifting from an exact signed seed determinant. It has no
test oracle, positivity premise, selection of a representative, or count. -/
theorem oneRepeat_restored_positive_of_seed_with_row_doubles
    (q : C22ProjectiveRoot) (α β : Fin 2) (δ y c d : K) (hy : y≠0) (hd : d≠0)
    (Z C N H : Finset K) (j : K)
    (zs : Fin 5 ≃ ↥Z) (ats : Fin 4 ≃ ↥H)
    (x6 : (Zᶜ : Finset K).card=6) (c5 : C.card=5) (n3 : N.card=3)
    (rowDoubled : (Zᶜ ∩ normalizedEndpoints).card=0 ∨ (Zᶜ ∩ normalizedEndpoints).card=2)
    (baseShare : C∩N={j}) (baseH : omittedCols C N=H)
    (baseErase : N.erase j={-1,1})
    (seed : ∀ w : C22ProjectiveRoot, aeval (inverseEvaluationRoot w)
      (integralBordered N j (-1) 1 zs ats).det=0) :
    (oneRepeatRestoredRow Z α δ y,oneRepeatRestoredColumn C N β c d) ∈ positiveSites q 8 8 ∧
    (oneRepeatRestoredColumn C N β c d,oneRepeatRestoredRow Z α δ y) ∈ positiveSites q 8 8 := by
  classical
  let U := oneRepeatRestoredRow Z α δ y
  let V := oneRepeatRestoredColumn C N β c d
  let R := affineKey δ y hy
  let T := affineKey c d hd
  let h := c+d*j
  let l := δ+y*(-1)
  let r := δ+y*1
  have xRead : keys U α=Zᶜ.image R := by
    simp [U,oneRepeatRestoredRow,slices,R,affineKey]
  have yRead : keys U (opp α)=normalizedEndpoints.image R := by
    simp [U,oneRepeatRestoredRow,slices,R,affineKey,opp_ne α]
  have cRead : keys V β=C.image T := by
    simp [V,oneRepeatRestoredColumn,slices,T,affineKey]
  have nRead : keys V (opp β)=N.image T := by
    simp [V,oneRepeatRestoredColumn,slices,T,affineKey,opp_ne β]
  have zr : (keys U α)ᶜ=Z.image R := by
    rw [xRead,affineComplement,compl_compl]
  have ar : omittedCols (keys V β) (keys V (opp β))=H.image T := by
    rw [cRead,nRead,affineOmit,baseH]
  have yi : keys U (opp α)={l,r} := by
    rw [yRead,normalizedEndpoints,Finset.image_insert,Finset.image_singleton]
    rfl
  have sh : keys V β ∩ keys V (opp β)={h} := by
    rw [cRead,nRead,affineInter,baseShare,Finset.image_singleton]
    rfl
  have er : (keys V (opp β)).erase h={c+d*(-1),c+d*1} := by
    rw [nRead,show h=T (j) from rfl,affineErase,baseErase,
      Finset.image_insert,Finset.image_singleton]
    rfl
  have sharedRows : keys U α ∩ keys U (opp α) = (Zᶜ ∩ normalizedEndpoints).image R := by
    rw [xRead,yRead,affineInter]
  have my : normalizedEndpoints.card=2 := by decide
  have ux : (keys U α).card=6 := by rw [xRead,Finset.card_image_of_injective _ R.injective,x6]
  have uy : (keys U (opp α)).card=2 := by rw [yRead,Finset.card_image_of_injective _ R.injective,my]
  have vc : (keys V β).card=5 := by rw [cRead,Finset.card_image_of_injective _ T.injective,c5]
  have vn : (keys V (opp β)).card=3 := by rw [nRead,Finset.card_image_of_injective _ T.injective,n3]
  obtain ⟨u8,u6⟩ := twoSizes U α 6 2 ux uy (by decide)
  obtain ⟨v8,v5⟩ := twoSizes V β 5 3 vc vn (by decide)
  have uRead : doubles U=(Zᶜ ∩ normalizedEndpoints).card := by
    rw [twoDouble U α,sharedRows,Finset.card_image_of_injective _ R.injective]
  have v1 : doubles V=1 := by rw [twoDouble V β,sh,Finset.card_singleton]
  have lr : l≠r := fun e => (by decide : (-1 : K)≠1) (R.injective e)
  let z : Fin 5 ≃ ↥((keys U α)ᶜ) :=
    zr.symm ▸ (zs.trans (affineImageOrder R Z))
  let a : Fin 4 ≃ ↥(omittedCols (keys V β) (keys V (opp β))) :=
    ar.symm ▸ (ats.trans (affineImageOrder T H))
  have zz (i : Fin 5) : (z i).val=δ+y*(zs i).val := by
    dsimp only [z]
    rw [castOrder_value zr]
    rfl
  have aa (j : Fin 4) : (a j).val=c+d*(ats j).val := by
    dsimp only [a]
    rw [castOrder_value ar]
    rfl
  obtain ⟨q',ph⟩ := exists_affine_phase_root q hy hd
  have original := (affine_bordered_zero_iff q q' ph hy hd δ c (j)
    z a zs ats zz aa er baseErase).mpr (seed q)
  rcases rowDoubled with zero | two
  · exact oneRepeat_positive_both_of_original_integral_zero q α β h l r lr
      u8 v8 u6 v5 (uRead.trans zero) v1 yi sh z a original
  · exact oneRepeat_nested_positive_both_of_original_integral_zero q α β h l r lr
      u8 v8 u6 v5 (uRead.trans two) v1 yi sh z a original

/-- Both-order lifting from an exact signed seed determinant. It has no
test oracle, positivity premise, selection of a representative, or count. -/
theorem oneRepeat_restored_positive_of_seed
    (q : C22ProjectiveRoot) (α β : Fin 2) (δ y c d : K) (hy : y≠0) (hd : d≠0)
    (Z C N H : Finset K) (j : K)
    (zs : Fin 5 ≃ ↥Z) (ats : Fin 4 ≃ ↥H)
    (x6 : (Zᶜ : Finset K).card=6) (c5 : C.card=5) (n3 : N.card=3)
    (shortApart : Zᶜ ∩ normalizedEndpoints=∅)
    (baseShare : C∩N={j}) (baseH : omittedCols C N=H)
    (baseErase : N.erase j={-1,1})
    (seed : ∀ w : C22ProjectiveRoot, aeval (inverseEvaluationRoot w)
      (integralBordered N j (-1) 1 zs ats).det=0) :
    (oneRepeatRestoredRow Z α δ y,oneRepeatRestoredColumn C N β c d) ∈ positiveSites q 8 8 ∧
    (oneRepeatRestoredColumn C N β c d,oneRepeatRestoredRow Z α δ y) ∈ positiveSites q 8 8 := by
  apply oneRepeat_restored_positive_of_seed_with_row_doubles q α β δ y c d hy hd
    Z C N H j zs ats x6 c5 n3 ?_ baseShare baseH baseErase seed
  exact Or.inl (by rw [shortApart,Finset.card_empty])

/-- Every independently restored, originally ordered B3 mask is positive
in both orders at the supplied q. No fixed mod1013 zero, central family,
isolation or count is used. The powered q' is merely the character on the
exact normalized seed; the conclusion concerns q throughout. -/
theorem oneRepeatB3_restored_positive
    (q : C22ProjectiveRoot) (t α β : Fin 2) (δ y c d : K) (hy : y≠0) (hd : d≠0) :
    (oneRepeatB3Row α δ y,oneRepeatB3Column t β c d) ∈ positiveSites q 8 8 ∧
    (oneRepeatB3Column t β c d,oneRepeatB3Row α δ y) ∈ positiveSites q 8 8 := by
  obtain ⟨mx,_,mc,mn⟩ := b3sizes t
  have s := oneRepeat_restored_positive_of_seed q α β δ y c d hy hd
    oneRepeatB3Z (oneRepeatB3C t) (oneRepeatB3N t) (oneRepeatB3H t) (oneRepeatB3h t)
    b3z (b3a t) mx mc mn
    (by decide) (b3inter t) (b3omitted t) (b3erase t) (fun w => b3raw w t)
  simpa only [oneRepeatB3Row,oneRepeatB3Column,oneRepeatRestoredRow,oneRepeatRestoredColumn]
    using s

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.OneRepeat
