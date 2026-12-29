module

public import Cyc22ZeroRepeatPositiveNonconstantMidpoint
public import Cyc22BandEightConstantActualQuintic
import Mathlib.Algebra.BigOperators.Fin

open Legendre.Kary.Signed.C22PrimeNewton renaming F → K

set_option autoImplicit false

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.ConstantRows

open scoped BigOperators Classical
open Legendre.Kary.Signed.C22PrimeNewton (primeFact)
attribute [local instance] primeFact

/-- The original five-key C center and the six-key complement's p2 before
a specific actual minority key is removed. -/
@[expose] def originalColumnMean (C : Finset K) : K := (∑ x ∈ C,x)/5

/-- Quadratic moment of omitted column residues about the column mean. -/
@[expose] def complementP2 (C : Finset K) : K :=
  ∑ x ∈ Cᶜ, (x-originalColumnMean C)^2

theorem original_column_complement_sum (C : Finset K) (hC : C.card = 5) :
    (∑ x ∈ Cᶜ, (x-originalColumnMean C)) = 0 := by
  let o := originalColumnMean C
  have all : (∑ x : K, (x-o)) = 0 :=
    (by decide : ∀ o : K, (∑ x : K, (x-o)) = 0) o
  have sum : (∑ x ∈ C, (x-o)) = 0 := by
    unfold o originalColumnMean
    rw [Finset.sum_sub_distrib,Finset.sum_const,hC,nsmul_eq_mul]
    field_simp [(by decide : (5 : K) ≠ 0)]; ring
  have both : (∑ x ∈ C, (x-o))+(∑ x ∈ Cᶜ, (x-o)) = ∑ x : K, (x-o) := by
    exact Finset.sum_add_sum_compl _ _
  rw [sum,all,zero_add] at both
  exact both

/-- Actual p2/e2 of the five original columns Cᶜ with the physical l erased.
There is no coset requirement; the change of center is from l-o and C alone. -/
theorem original_omission_p2_e2
    (C : Finset K) (hC : C.card = 5) (l : K) (hl : l ∉ C)
    (L : OmittedFive (Cᶜ.erase l)) :
    let b := l-originalColumnMean C
    L.p2 = complementP2 C+b^2 ∧
      L.e2 = -(complementP2 C)/2-b^2/2 := by
  let S := Cᶜ.erase l
  let o := originalColumnMean C
  let b := l-o
  have meml : l ∈ Cᶜ := Finset.mem_compl.mpr hl
  have sz : S.card = 5 := by
    unfold S
    rw [Finset.card_erase_of_mem meml,Finset.card_compl,hC,ZMod.card]
  have raw1e : b+(∑ x ∈ S,(x-o)) = 0 := by
    change (l-o)+(∑ x ∈ Cᶜ.erase l,(x-o)) = 0
    rw [← Finset.sum_insert (f := fun x => x-o) (Finset.notMem_erase l _),
      Finset.insert_erase meml]
    exact original_column_complement_sum C hC
  have raw1 : (∑ x ∈ S,(x-o)) = -b := by linear_combination raw1e
  have raw2e : b^2+(∑ x ∈ S,(x-o)^2) = complementP2 C := by
    change (l-o)^2+(∑ x ∈ Cᶜ.erase l,(x-o)^2) = _
    rw [← Finset.sum_insert (f := fun x => (x-o)^2) (Finset.notMem_erase l _),
      Finset.insert_erase meml]
    rfl
  have raw2 : (∑ x ∈ S,(x-o)^2) = complementP2 C-b^2 := by linear_combination raw2e
  have mean : omittedCenter S = o-b/5 := by
    rw [Finset.sum_sub_distrib,Finset.sum_const,sz,nsmul_eq_mul] at raw1
    have e : (∑ x ∈ S,x) = 5*o-b := by linear_combination raw1
    rw [omittedCenter,e]
    field_simp [(by decide : (5 : K) ≠ 0)]
  have p2 : L.p2 = complementP2 C+b^2 := by
    calc
      _ = ∑ x : ↥S, (x.val-omittedCenter S)^2 := L.listing.sum_comp _
      _ = ∑ x ∈ S, (x-omittedCenter S)^2 :=
          Finset.sum_coe_sort S (fun x => (x-omittedCenter S)^2)
      _ = (∑ x ∈ S,(x-o)^2)+(2*(b/5))*(∑ x ∈ S,(x-o))+5*(b/5)^2 := by
        rw [mean,Finset.mul_sum,← Finset.sum_add_distrib]
        rw [show 5*(b/5)^2 = ∑ _ ∈ S,(b/5)^2 by
          rw [Finset.sum_const,sz,nsmul_eq_mul,Nat.cast_ofNat],
          ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun _ _ => by ring
      _ = _ := by
        rw [raw1,raw2,div_eq_mul_inv,show (5 : K)⁻¹ = 9 from inv_eq_of_mul_eq_one_right (by decide)]
        have f : (5 : K)*9^2-2*9-1 = 1 := by decide
        linear_combination b^2*f
  have n2 : L.p2+2*L.e2 = 0 := by
    calc
      _ = (∑ i,L.t i)^2 := by
        simp only [OmittedFive.p2,OmittedFive.e2,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero,
          show (0 : Fin 4).succ = 1 by rfl, show (0 : Fin 3).succ.succ = 2 by rfl,
          show (0 : Fin 2).succ.succ.succ = 3 by rfl,
          show (0 : Fin 1).succ.succ.succ.succ = 4 by rfl]
        ring
      _ = _ := by rw [L.sum_zero sz]; simp
  refine ⟨p2,?_⟩
  rw [p2] at n2
  change L.e2 = -(complementP2 C)/2-b^2/2
  rw [div_eq_mul_inv,div_eq_mul_inv,show (2 : K)⁻¹ = 6 from inv_eq_of_mul_eq_one_right (by decide)]
  have hchar : (1 : K)-6*2=0 := by decide
  linear_combination 6*n2 + L.e2*hchar

/-- Affine on the original N keys, with the constant coefficient expressed
in the column-centered coordinate b. Retains derivative weights at raw keys. -/
theorem nonconstant_affine_centred_moments
    (C N : Finset K) (sep : Disjoint C N) (x y z o u v : K)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) (hN : N = {x,y,z})
    (affine : ∀ t ∈ N, keyRootValue C t = u*(t-o)+v) :
    let s := (x-o)+(y-o)+(z-o)
    let M (j : ℕ) :=
      physicalOmissionWeight C N x*(x-o)^j+
      physicalOmissionWeight C N y*(y-o)^j+
      physicalOmissionWeight C N z*(z-o)^j
    M 0 = 0 ∧ M 1 = u ∧ M 2 = s*u+v := by
  let a := x-o
  let b := y-o
  let c := z-o
  have nx : x ∈ N := by simp [hN]
  have ny : y ∈ N := by simp [hN]
  have nz : z ∈ N := by simp [hN]
  have dx : (keyRootPoly N).derivative.eval x = (a-b)*(a-c) := by
    rw [three_key_derivative C N sep y z x hyz hxy.symm hxz.symm
      (by rw [hN]; ext t; simp [or_left_comm,or_comm])]
    dsimp [a,b,c]; ring
  have dy : (keyRootPoly N).derivative.eval y = (b-a)*(b-c) := by
    rw [three_key_derivative C N sep x z y hxz hxy hyz.symm
      (by rw [hN]; ext t; simp [or_comm])]
    dsimp [a,b,c]; ring
  have dz : (keyRootPoly N).derivative.eval z = (c-a)*(c-b) := by
    rw [three_key_derivative C N sep x y z hxy hxz hyz hN]
    dsimp [a,b,c]; ring
  have distinct (i j : K) (e : i ≠ j) : i-o ≠ j-o := by
    intro q
    apply e
    simpa using congrArg (fun t : K => t+o) q
  obtain ⟨p0,p1,p2,p3,_⟩ := low_moments a b c (1 : K)
    (distinct x y hxy) (distinct x z hxz) (distinct y z hyz)
  have convert (j : ℕ) :
      physicalOmissionWeight C N x*a^j+
      physicalOmissionWeight C N y*b^j+
      physicalOmissionWeight C N z*c^j =
      u*moment a b c 1 (j+1)+v*moment a b c 1 j := by
    rw [physicalOmissionWeight,physicalOmissionWeight,physicalOmissionWeight,
      dx,dy,dz,affine x nx,affine y ny,affine z nz]
    simp only [moment,div_eq_mul_inv,one_mul,pow_add,pow_one]
    change (u*a+v)*((a-b)*(a-c))⁻¹*a^j+(u*b+v)*((b-a)*(b-c))⁻¹*b^j+
      (u*c+v)*((c-a)*(c-b))⁻¹*c^j = _
    ring
  exact ⟨(convert 0).trans (by rw [p1,p0]; ring),
    (convert 1).trans (by rw [p2,p1]; ring),
    (convert 2).trans (by rw [p3,p2]; ring)⟩

private theorem nonconstant_pair_two_shape (A gap B0 x y b : K) :
    A*(B0-b^2/2)+(gap*(x-y))^2/6 =
      -((A+gap^2)/2)*b^2+
      (A*B0+gap^2*((x+y+b)^2-4*(x*y+x*b+y*b))/6)+
      (gap^2*(x+y+b)/3)*b := by
  simp only [div_eq_mul_inv,show (2 : K)⁻¹ = 6 from inv_eq_of_mul_eq_one_right (by decide),
    show (6 : K)⁻¹ = 2 from inv_eq_of_mul_eq_one_right (by decide),
      show (3 : K)⁻¹ = 4 from inv_eq_of_mul_eq_one_right (by decide)]
  ring

/-- Actual grade-two equation on the original disjoint ordered C,N branch.
All weights are interpreted at raw keys; s and v are in (t-o_C) coordinates. -/
theorem nonconstant_grade_two_relation (C N : Finset K) (sep : Disjoint C N)
    (x y z u v A ygap scale : K)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) (hN : N = {x,y,z})
    (hscale : scale ≠ 0)
    (affine : ∀ t ∈ N, keyRootValue C t = u*(t-originalColumnMean C)+v)
    (zero :
      let o := originalColumnMean C
      let Q (i j l : K) := A*(-(complementP2 C)/2-(l-o)^2/2)+(ygap*(i-j))^2/6
      (scale*physicalOmissionWeight C N z)*Q x y z+
      (scale*physicalOmissionWeight C N y)*Q x z y+
      (scale*physicalOmissionWeight C N x)*Q y z x = 0) :
    let o := originalColumnMean C
    let s := (x-o)+(y-o)+(z-o)
    (A+ygap^2)*(s*u+v) = (2/3)*s*ygap^2*u := by
  let o := originalColumnMean C
  let a := x-o
  let b := y-o
  let c := z-o
  let s := a+b+c
  let p := a*b+a*c+b*c
  let B0 := -(complementP2 C)/2
  let U := -((A+ygap^2)/2)
  let Q := A*B0+ygap^2*(s^2-4*p)/6
  let L := ygap^2*s/3
  let w (k : K) := physicalOmissionWeight C N k
  obtain ⟨m0,m1,m2⟩ := nonconstant_affine_centred_moments C N sep x y z o u v
    hxy hxz hyz hN affine
  have qz : A*(B0-c^2/2)+(ygap*(x-y))^2/6 = U*c^2+Q+L*c := by
    rw [show x-y = a-b by dsimp [a,b]; ring, nonconstant_pair_two_shape]
  have qy : A*(B0-b^2/2)+(ygap*(x-z))^2/6 = U*b^2+Q+L*b := by
    rw [show x-z = a-c by dsimp [a,c]; ring, nonconstant_pair_two_shape]
    dsimp [U,Q,L,s,p]
    ring
  have qx : A*(B0-a^2/2)+(ygap*(y-z))^2/6 = U*a^2+Q+L*a := by
    rw [show y-z = b-c by dsimp [b,c]; ring, nonconstant_pair_two_shape]
    dsimp [U,Q,L,s,p]
    ring
  change (scale*w z)*(A*(B0-c^2/2)+(ygap*(x-y))^2/6)+
    (scale*w y)*(A*(B0-b^2/2)+(ygap*(x-z))^2/6)+
    (scale*w x)*(A*(B0-a^2/2)+(ygap*(y-z))^2/6) = 0 at zero
  rw [qz,qy,qx] at zero
  have ez : scale*(U*(s*u+v)+L*u) = 0 := by
    change w x*a^0+w y*b^0+w z*c^0 = 0 at m0
    change w x*a^1+w y*b^1+w z*c^1 = u at m1
    change w x*a^2+w y*b^2+w z*c^2 = s*u+v at m2
    simp only [pow_zero,mul_one,pow_one] at m0 m1
    linear_combination zero-scale*U*m2-scale*Q*m0-scale*L*m1
  have eq := (mul_eq_zero.mp ez).resolve_left hscale
  change (A+ygap^2)*(s*u+v) = (2/3)*s*ygap^2*u
  dsimp only [U,L] at eq
  simp only [div_eq_mul_inv,show (2 : K)⁻¹ = 6 from inv_eq_of_mul_eq_one_right (by decide),
    show (3 : K)⁻¹ = 4 from inv_eq_of_mul_eq_one_right (by decide)] at eq ⊢
  have hchar : (1 : K)-12=0 := by decide
  linear_combination -(2 : K)*eq + ((A+ygap^2)*(s*u+v))*hchar

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.ConstantRows
