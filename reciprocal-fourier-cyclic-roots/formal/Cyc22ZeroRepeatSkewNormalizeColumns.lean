module

public import Cyc22ZeroRepeatSkewRowSameOrder

import Mathlib.Algebra.BigOperators.Fin

open Legendre.Kary.Signed.C22PrimeNewton renaming F → K

set_option autoImplicit false

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.ConstantRows

open scoped BigOperators Classical
open Legendre.Kary.Signed.C22PrimeNewton (primeFact)
open BandEight.ZeroRepeat (omittedCols)
open RF.CyclicRootRoles.At22.ZeroRepeat
attribute [local instance] primeFact

theorem affine_key_product (S : Finset K) (m o x : K) (hm : m ≠ 0) :
    keyRootValue (S.image (fun t => o+m*t)) (o+m*x) = m^S.card*keyRootValue S x := by
  have inj : Function.Injective (fun t : K => o+m*t) :=
    fun _ _ e => mul_left_cancel₀ hm (add_left_cancel e)
  rw [keyRootValue,Finset.prod_image inj.injOn]
  have read : (∏ t ∈ S, (o+m*x-(o+m*t))) = ∏ t ∈ S,m*(x-t) := by
    exact Finset.prod_congr rfl fun _ _ => by ring
  rw [read,Finset.prod_mul_distrib,Finset.prod_const,keyRootValue]

private theorem screened_of_affine (C N : Finset K) (sep : Disjoint C N) (card : N.card = 3)
    (u v : K) (affine : ∀ k ∈ N,keyRootValue C k = u*k+v) :
    normalizedAffineScreen C N 0 = 0 ∧ normalizedAffineScreen C N 1 = u := by
  obtain ⟨x,y,z,xy,xz,yz,hN⟩ := Finset.card_eq_three.mp card
  have law (k : K) (hk : k ∈ N) :
      keyRootValue (N.erase k) k = (keyRootPoly N).derivative.eval k :=
    (key_derivative_at_omission C N sep k hk).2.symm
  have read (j : ℕ) :
      normalizedAffineScreen C N j =
        physicalOmissionWeight C N x*x^j+physicalOmissionWeight C N y*y^j+
          physicalOmissionWeight C N z*z^j := by
    have f : (∑ k ∈ N, (keyRootValue C k / keyRootValue (N.erase k) k)*k^j) =
        ∑ k ∈ N, physicalOmissionWeight C N k*k^j := by
      apply Finset.sum_congr rfl
      intro k hk
      rw [law k hk,physicalOmissionWeight]
    rw [normalizedAffineScreen,f]
    rw [hN]
    simp only [Finset.sum_insert,Finset.mem_insert,Finset.mem_singleton,xy,xz,yz,
      or_false,not_false_eq_true,Finset.sum_singleton]
    ring
  obtain ⟨h0,h1,_⟩ := nonconstant_affine_centred_moments C N sep x y z 0 u v
    xy xz yz hN (fun k hk => by simpa using affine k hk)
  exact ⟨(read 0).trans (by simpa using h0),(read 1).trans (by simpa using h1)⟩

private theorem normal_affine_unique (C N : Finset K) (card : N.card = 3)
    (u v u' v' : K) (a : ∀ k ∈ N,keyRootValue C k = u*k+v)
    (b : ∀ k ∈ N,keyRootValue C k = u'*k+v') : u = u' ∧ v = v' := by
  obtain ⟨x,y,z,xy,_,_,hN⟩ := Finset.card_eq_three.mp card
  have nx : x ∈ N := by simp [hN]
  have ny : y ∈ N := by simp [hN]
  have ex := (a x nx).symm.trans (b x nx)
  have ey := (a y ny).symm.trans (b y ny)
  have h : (u-u')*(x-y) = 0 := by linear_combination ex-ey
  have eu : u = u' := sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_right (sub_ne_zero.mpr xy))
  rw [eu] at ex
  exact ⟨eu,add_left_cancel ex⟩

/-- Normalize both original sets before using either remainder hypothesis. -/
theorem normalize_original_column_pair (C N : Finset K) (hC : C.card = 5)
    (ncard : N.card = 3) (sep : Disjoint C N) :
    ∃ (k : Fin 6) (m : K) (B : Finset K), m ≠ 0 ∧
      B ∈ (centeredColumnChart k)ᶜ.powersetCard 3 ∧
      C = (centeredColumnChart k).image (fun x => originalColumnMean C+m*x) ∧
      N = B.image (fun x => originalColumnMean C+m*x) := by
  let o := originalColumnMean C
  let shift : K → K := fun x => x-o
  have shiftInj : Function.Injective shift := by
    intro i j e
    simpa [shift] using congrArg (fun v : K => v+o) e
  let C0 := C.image shift
  have C0card : C0.card = 5 := (Finset.card_image_of_injective _ shiftInj).trans hC
  have C0sum : (∑ x ∈ C0,x) = 0 := by
    unfold C0
    rw [Finset.sum_image shiftInj.injOn]
    simp only [shift,Finset.sum_sub_distrib,Finset.sum_const,hC,nsmul_eq_mul,o,originalColumnMean]
    field_simp [(by decide : (5 : K) ≠ 0)]; ring
  have c0mem : C0 ∈ centeredFiveSets :=
    Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,C0card⟩,C0sum⟩
  obtain ⟨k,m,hm,orbit⟩ := centered_five_scalar_cover ⟨C0,c0mem⟩
  let A := centeredColumnChart k
  let f : K → K := fun x => o+m*x
  let g : K → K := fun x => (x-o)/m
  have left (x : K) : f (g x) = x := by dsimp [f,g]; field_simp [hm]; ring
  have gi : Function.Injective g := fun x y e => (left x).symm.trans ((congrArg f e).trans (left y))
  have Cread : C = A.image f := by
    have cf : C0.image (fun x => x+o) = C := by
      unfold C0
      rw [Finset.image_image]
      have id : (fun x : K => x+o) ∘ shift = id := by funext x; dsimp [shift]; ring
      rw [id,Finset.image_id]
    change C0 = A.image (fun x => m*x) at orbit
    rw [orbit,Finset.image_image] at cf
    have eq : (fun x : K => x+o) ∘ (fun x => m*x) = f := by
      funext x
      dsimp [f]
      ring
    rw [eq] at cf
    exact cf.symm
  let B := N.image g
  have Nread : N = B.image f := by
    unfold B
    rw [Finset.image_image]
    have e : f ∘ g = id := funext left
    rw [e,Finset.image_id]
  have bcard : B.card = 3 := (Finset.card_image_of_injective _ gi).trans ncard
  have absep : Disjoint A B := by
    apply Finset.disjoint_left.mpr
    intro x xa xb
    refine Finset.disjoint_left.mp sep (show f x ∈ C from ?_) ?_
    · rw [Cread]; exact Finset.mem_image_of_mem f xa
    · rw [Nread]; exact Finset.mem_image_of_mem f xb
  refine ⟨k,m,B,hm,Finset.mem_powersetCard.mpr ⟨?_,bcard⟩,Cread,Nread⟩
  intro x hx
  exact Finset.mem_compl.mpr fun hc => Finset.disjoint_left.mp absep hc hx

/-- Normalization on exact original C,N keys, at the actual original C mean.
The two image equalities state the original chart at this physical scale;
the five measured scalar readbacks are not separate hypotheses. -/
theorem skew_normalize_original_columns
    (C N : Finset K) (hC : C.card = 5) (sep : Disjoint C N) (n : Fin 3 ≃ ↥N)
    (u v : K) (hu0 : u ≠ 0)
    (affine : ∀ k ∈ N,keyRootValue C k = u*(k-originalColumnMean C)+v) :
    ∃ (t : Fin 3) (m : K), m ≠ 0 ∧
      C = (skewCChart t).image (fun x => originalColumnMean C+m*x) ∧
      N = (skewNChart t).image (fun x => originalColumnMean C+m*x) ∧
      u = m^4*skewSlope t ∧ v = m^5*skewIntercept t ∧
      (∑ k : Fin 3,((n k).val-originalColumnMean C)) = m*skewS t ∧
      (((n 0).val-originalColumnMean C)*((n 1).val-originalColumnMean C)+
       ((n 0).val-originalColumnMean C)*((n 2).val-originalColumnMean C)+
       ((n 1).val-originalColumnMean C)*((n 2).val-originalColumnMean C)) = m^2*skewP t ∧
      complementP2 C = m^2*skewQ2 t := by
  let o := originalColumnMean C
  have ncard : N.card = 3 := by
    simpa only [Fintype.card_coe,Fintype.card_fin] using (Fintype.card_congr n).symm
  obtain ⟨k,m,B,hm,inFilter,Cread,Nread⟩ := normalize_original_column_pair C N hC ncard sep
  let A := centeredColumnChart k
  let f : K → K := fun x => o+m*x
  let g : K → K := fun x => (x-o)/m
  have fi : Function.Injective f := fun _ _ e => mul_left_cancel₀ hm (add_left_cancel e)
  have left (x : K) : f (g x) = x := by dsimp [f,g]; field_simp [hm]; ring
  change C = A.image f at Cread
  change N = B.image f at Nread
  change B ∈ Aᶜ.powersetCard 3 at inFilter
  obtain ⟨incl,bcard⟩ := Finset.mem_powersetCard.mp inFilter
  have absep : Disjoint A B :=
    Finset.disjoint_left.mpr fun _ ha hb => Finset.mem_compl.mp (incl hb) ha
  have A5 : A.card = 5 := by
    have e := congrArg Finset.card Cread
    rwa [Finset.card_image_of_injective _ fi,hC,eq_comm] at e
  have normAffine (x : K) (hx : x ∈ B) :
      keyRootValue A x = (u/m^4)*x+v/m^5 := by
    have fx : f x ∈ N := by rw [Nread]; exact Finset.mem_image_of_mem f hx
    have prod := affine_key_product A m o x hm
    change keyRootValue (A.image f) (f x) = m^A.card*keyRootValue A x at prod
    rw [← Cread,A5,affine (f x) fx] at prod
    dsimp [f] at prod
    have f0 : o+m*x-o = m*x := by ring
    rw [f0] at prod
    apply mul_right_cancel₀ (pow_ne_zero 5 hm)
    calc
      _ = u*(m*x)+v := by rw [prod]; ring
      _ = _ := by field_simp [hm]
  obtain ⟨z0,z1⟩ := screened_of_affine A B absep bcard (u/m^4) (v/m^5) normAffine
  have survivor := centered_column_affine_cut k ⟨B,inFilter⟩ z0
    (by rw [z1]; exact div_ne_zero hu0 (pow_ne_zero _ hm))
  have found : ∃ t : Fin 3, A = skewCChart t ∧ B = skewNChart t := by
    rcases survivor with ⟨rfl,h⟩ | ⟨rfl,h⟩ | ⟨rfl,h⟩
    · exact ⟨0,rfl,h⟩
    · exact ⟨1,rfl,h⟩
    · exact ⟨2,rfl,h⟩
  obtain ⟨t,aEq,bEq⟩ := found
  obtain ⟨aLine,aSum,aQ,aP,_,_,_⟩ := skew_chart_scalar_records t
  have normLine : ∀ x ∈ B,keyRootValue A x = skewSlope t*x+skewIntercept t := by
    intro x hx
    rw [aEq]
    exact aLine x (bEq ▸ hx)
  obtain ⟨mU,mV⟩ := normal_affine_unique A B bcard _ _ _ _ normAffine normLine
  have uRead : u = m^4*skewSlope t := by
    have e := (div_eq_iff (pow_ne_zero 4 hm)).mp mU
    simpa only [mul_comm] using e
  have vRead : v = m^5*skewIntercept t := by
    have e := (div_eq_iff (pow_ne_zero 5 hm)).mp mV
    simpa only [mul_comm] using e
  have Npower (j : ℕ) :
      (∑ i : Fin 3,((n i).val-o)^j) = m^j*(∑ x ∈ B,x^j) := by
    rw [n.sum_comp (fun x : ↥N => (x.val-o)^j),
      Finset.sum_coe_sort N (fun x => (x-o)^j),Nread,
      Finset.sum_image fi.injOn,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x _
    dsimp [f]
    rw [show o+m*x-o=m*x by ring,mul_pow]
  have sRead : (∑ i : Fin 3,((n i).val-o)) = m*skewS t := by
    have e := Npower 1
    simpa only [pow_one,bEq,aSum] using e
  have pRead :
      (((n 0).val-o)*((n 1).val-o)+((n 0).val-o)*((n 2).val-o)+
        ((n 1).val-o)*((n 2).val-o)) = m^2*skewP t := by
    have squares := Npower 2
    rw [bEq,aP] at squares
    simp only [Fin.sum_univ_three] at squares sRead
    apply mul_left_cancel₀ (by decide : (2 : K) ≠ 0)
    linear_combination -squares+((n 0).val-o+(n 1).val-o+(n 2).val-o+m*skewS t)*sRead
  have comp : Cᶜ = Aᶜ.image f := by
    ext x
    constructor
    · intro hx
      apply Finset.mem_image.mpr
      refine ⟨g x,Finset.mem_compl.mpr ?_,left x⟩
      intro e
      apply Finset.mem_compl.mp hx
      rw [Cread,← left x]
      exact Finset.mem_image_of_mem f e
    · intro hx
      obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hx
      apply Finset.mem_compl.mpr
      intro hc
      rw [Cread] at hc
      obtain ⟨v,hv,eq⟩ := Finset.mem_image.mp hc
      exact Finset.mem_compl.mp hp (fi eq ▸ hv)
  have qRead : complementP2 C = m^2*skewQ2 t := by
    rw [complementP2,comp,Finset.sum_image fi.injOn,← aQ,← aEq,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x _
    dsimp [f,o]
    rw [show originalColumnMean C+m*x-originalColumnMean C=m*x by ring,mul_pow]
  exact ⟨t,m,hm,by simpa only [aEq] using Cread,by simpa only [bEq] using Nread,
    uRead,vRead,sRead,pRead,qRead⟩

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.ConstantRows
