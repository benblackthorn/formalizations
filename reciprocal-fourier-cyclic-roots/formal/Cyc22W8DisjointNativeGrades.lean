module

public import Cyc22W8DisjointChartParity
import Cyc22BandEightOneRepeatAffineCenters
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Data.Fin.VecNotation

public section

open Legendre.Kary.Signed.C22PrimeNewton renaming F → K

noncomputable section
namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.OneRepeat

open AdjFold.Twelve (opp)
open ZeroRepeat (omittedCols)
open Polynomial
open scoped BigOperators
attribute [local instance] Legendre.Kary.Signed.C22PrimeNewton.primeFact

/-- Append the genuine fifth Vandermonde key in the actual old order. -/
private theorem w8_append_vandermonde (H : Fin 4 → K) (v : K) :
    (Matrix.vandermonde (oneRepeatLongKeys H v)).det =
      (Matrix.vandermonde H).det*(∏ i : Fin 4,(v-H i)) := by
  have f50 : Finset.Ioi (0 : Fin 5) = {1,2,3,4} := by decide
  have f51 : Finset.Ioi (1 : Fin 5) = {2,3,4} := by decide
  have f52 : Finset.Ioi (2 : Fin 5) = {3,4} := by decide
  have f53 : Finset.Ioi (3 : Fin 5) = {4} := by decide
  have f54 : Finset.Ioi (4 : Fin 5) = ∅ := by decide
  have f40 : Finset.Ioi (0 : Fin 4) = {1,2,3} := by decide
  have f41 : Finset.Ioi (1 : Fin 4) = {2,3} := by decide
  have f42 : Finset.Ioi (2 : Fin 4) = {3} := by decide
  have f43 : Finset.Ioi (3 : Fin 4) = ∅ := by decide
  have rd : oneRepeatLongKeys H v = ![H 0,H 1,H 2,H 3,v] := by
    funext i
    fin_cases i <;> rfl
  rw [rd,Matrix.det_vandermonde,Matrix.det_vandermonde]
  simp only [Fin.prod_univ_succ,Fin.prod_univ_zero,mul_one]
  simp (disch := decide) [f50,f51,f52,f53,f54,f40,f41,f42,f43]; ring

private theorem w8_affine_array_image {n : ℕ} (S : Finset K) (e : Fin n ≃ ↥S)
    (f : K → K) : Finset.univ.image (fun i => f (e i).val) = S.image f := by
  classical
  ext x
  constructor
  · intro hx
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_image.mpr ⟨(e i).val,(e i).property,rfl⟩
  · intro hx
    obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨i,hi⟩ := e.surjective ⟨t,ht⟩
    exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,
      congrArg (fun x : ↥S => f x.val) hi⟩

/-- The normalized first and third coefficient constraints are established
from the actual same physical labels. The correction contributes only
at higher valuation, as already paid by positive_W_low. -/
theorem NativeLabels.w8_disjoint_native_grades
    {U V : Shore} {α β : Fin 2} {h : K} (L : NativeLabels U V α β h)
    (q : C22ProjectiveRoot) (pos : (U,V) ∈ positiveSites q 8 8)
    (shared : keys V β ∩ keys V (opp β) = {h}) :
    let R := oneRepeatEndpointNormalize (L.y 0).val (L.y 1).val
    let T := oneRepeatEndpointNormalize (L.e 0).val (L.e 1).val
    let A : OneRepeatNormalizedChart := ⟨((keys U α)ᶜ).image R,T h,
      (omittedCols (keys V β) (keys V (opp β))).image T⟩
    (∑ x ∈ A.Z,x^2)*((∑ x ∈ A.H,x)/4)=A.h ∧
      (-1-A.h)*(∏ x ∈ A.H,(-1-x))+(1-A.h)*(∏ x ∈ A.H,(1-x))=0 := by
  classical
  let z := fun i : Fin 5 => (L.z i).val
  let a := fun i : Fin 4 => (L.a i).val
  let l := (L.y 0).val
  let r := (L.y 1).val
  let v₀ := (L.e 0).val
  let v₁ := (L.e 1).val
  let δ := (l+r)/2
  let y := (r-l)/2
  let c := (v₀+v₁)/2
  let d := (v₁-v₀)/2
  let R := oneRepeatEndpointNormalize l r
  let T := oneRepeatEndpointNormalize v₀ v₁
  let zn := fun i => R (z i)
  let an := fun i => T (a i)
  let A : OneRepeatNormalizedChart := ⟨((keys U α)ᶜ).image R,T h,
    (omittedCols (keys V β) (keys V (opp β))).image T⟩
  have zi : Function.Injective z := Subtype.val_injective.comp L.z.injective
  have ai : Function.Injective a := Subtype.val_injective.comp L.a.injective
  have yn : y≠0 := div_ne_zero (sub_ne_zero.mpr L.distinctY.symm) (by decide)
  have dn : d≠0 := div_ne_zero (sub_ne_zero.mpr L.distinctE.symm) (by decide)
  have rInj := oneRepeatEndpointNormalize_inj L.distinctY
  have tInj := oneRepeatEndpointNormalize_inj L.distinctE
  have zimg : Finset.univ.image zn=A.Z := w8_affine_array_image _ L.z R
  have aimg : Finset.univ.image an=A.H := w8_affine_array_image _ L.a T
  have zsum : (∑ x ∈ A.Z,x^2)=∑ i,zn i^2 := by
    rw [← zimg]
    exact Finset.sum_image (show Function.Injective zn from rInj.comp zi).injOn
  have asum : (∑ x ∈ A.H,x)=∑ i,an i := by
    rw [← aimg]
    exact Finset.sum_image (show Function.Injective an from tInj.comp ai).injOn
  have aprod (v : K) : (∏ x ∈ A.H,(v-x))=∏ i,(v-an i) := by
    rw [← aimg]
    exact Finset.prod_image (show Function.Injective an from tInj.comp ai).injOn
  have zread (i : Fin 5) : zn i*y=z i-δ := div_mul_cancel₀ _ yn
  have aread (i : Fin 4) : an i*d=a i-c := div_mul_cancel₀ _ dn
  have hread : A.h*d=h-c := div_mul_cancel₀ _ dn
  have aorig (i : Fin 4) : a i=c+d*an i := by
    linear_combination -(aread i)
  have hdiff : h-c=d*A.h := by linear_combination -hread
  have vread₀ : v₀=c+d*(-1) := by
    dsimp [c,d]
    field_simp [(by decide : (2 : K) ≠ 0)]
    ring
  have vread₁ : v₁=c+d*1 := by
    dsimp [c,d]
    field_simp [(by decide : (2 : K) ≠ 0)]
    ring
  have p2eq : (∑ i,(z i-δ)^2)=y^2*(∑ i,zn i^2) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [← zread i]
    ring
  have meq : (∑ i,a i)/4-c=d*((∑ i,an i)/4) := by
    simp only [Fin.sum_univ_four]
    rw [aorig 0,aorig 1,aorig 2,aorig 3]
    field_simp [(by decide : (4 : K) ≠ 0)]
    ring
  have av := oneRepeat_affine_centers_of_actual_W_low_zeros z a l r h v₀ v₁
    (∑ x∈keys U α,x) zi ai (fun i => L.avoid i 0) (fun i => L.avoid i 1)
    L.distinctY (L.notShared 0) (L.notShared 1) L.distinctE L.complementSum
    ⟨L.positive_W_low q pos shared (d:=11) (by decide),
      L.positive_W_low q pos shared (d:=12) (by decide),
      L.positive_W_low q pos shared (d:=13) (by decide)⟩
  change (∑ i,(z i-δ)^2)*((∑ i,a i)/4-c)=y^2*(h-c) at av
  rw [p2eq,meq,hdiff] at av
  have rc : (∑ i,zn i^2)*((∑ i,an i)/4)=A.h := by
    apply sub_eq_zero.mp
    exact (mul_eq_zero.mp
      (show (y^2*d)*((∑ i,zn i^2)*((∑ i,an i)/4)-A.h)=0 by
        linear_combination av)).resolve_left (mul_ne_zero (pow_ne_zero _ yn) dn)
  let C := 2*(288 : K)⁻¹*(Matrix.vandermonde z).det*
    (Matrix.vandermonde a).det*(r-l)
  have Cnz : C≠0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by decide)
      (inv_ne_zero (by decide : (288 : K) ≠ 0)))
      (Matrix.det_vandermonde_ne_zero_iff.mpr zi))
      (Matrix.det_vandermonde_ne_zero_iff.mpr ai)) (sub_ne_zero.mpr L.distinctY.symm)
  have lead (v : K) (avoid : ∀ i,a i≠v) (ne : v≠h) :
      (oneRepeatExpMainTermW z a l r h v).coeff 11 =
        C*((v-h)*(∏ i,(v-a i))) := by
    rw [(oneRepeat_exp_main_W_grade11_12 z a l r h v zi ai avoid
      L.distinctY ne).2.1,w8_append_vandermonde]
    dsimp [C]
    ring
  have p11 := L.positive_W_low q pos shared (d:=11) (by decide)
  change (oneRepeatExpMainTermW z a l r h v₀+
    oneRepeatExpMainTermW z a l r h v₁).coeff 11=0 at p11
  rw [Polynomial.coeff_add,lead v₀ (fun i => L.avoid i 0) (L.notShared 0),
    lead v₁ (fun i => L.avoid i 1) (L.notShared 1),← mul_add] at p11
  have raw := (mul_eq_zero.mp p11).resolve_left Cnz
  have normalize (v w : K) (hv : v=c+d*w) :
      (v-h)*(∏ i,(v-a i))=d^5*((w-A.h)*(∏ i,(w-an i))) := by
    have diffH : v-h=d*(w-A.h) := by
      linear_combination hv-hdiff
    have diff (i : Fin 4) : v-a i=d*(w-an i) := by
      linear_combination hv-aorig i
    rw [diffH]
    simp only [Fin.prod_univ_four]
    rw [diff 0,diff 1,diff 2,diff 3]
    ring
  rw [normalize v₀ (-1) vread₀,normalize v₁ 1 vread₁,← mul_add] at raw
  have lc := (mul_eq_zero.mp raw).resolve_left (pow_ne_zero _ dn)
  change (∑ x∈A.Z,x^2)*((∑ x∈A.H,x)/4)=A.h ∧
    (-1-A.h)*(∏ x∈A.H,(-1-x))+(1-A.h)*(∏ x∈A.H,(1-x))=0
  rw [zsum,asum,aprod,aprod]
  exact ⟨rc,lc⟩

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.OneRepeat
end
