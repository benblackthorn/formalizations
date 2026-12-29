module

public import Cyc22ZeroRepeatNonconstantGradeTwo

open Legendre.Kary.Signed.C22PrimeNewton renaming F → K

set_option autoImplicit false

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.ConstantRows

open scoped BigOperators Classical
open Legendre.Kary.Signed.C22PrimeNewton (primeFact)
attribute [local instance] primeFact

/-- Cubic moment of omitted column residues about the column mean. -/
@[expose] def complementP3 (C : Finset K) : K :=
  ∑ x ∈ Cᶜ, (x-originalColumnMean C)^3

/-- The omitted five-key third power sum, at its own actual mean.
In F11, 3/5=5; no assumption about the shape of C enters. -/
theorem original_omission_p3 (C : Finset K) (hC : C.card = 5) (l : K) (hl : l ∉ C)
    (L : OmittedFive (Cᶜ.erase l)) :
    let b := l-originalColumnMean C
    L.p3 = complementP3 C+5*b*complementP2 C-3*b^3 := by
  let S := Cᶜ.erase l
  let o := originalColumnMean C
  let b := l-o
  let d := b/5
  have meml : l ∈ Cᶜ := Finset.mem_compl.mpr hl
  have sz : S.card = 5 := by
    unfold S
    rw [Finset.card_erase_of_mem meml,Finset.card_compl,hC,ZMod.card]
  have raw (j : ℕ) :
      b^j+(∑ x ∈ S,(x-o)^j) = ∑ x ∈ Cᶜ,(x-o)^j := by
    change (l-o)^j+(∑ x ∈ Cᶜ.erase l,(x-o)^j) = _
    rw [← Finset.sum_insert (f := fun x => (x-o)^j) (Finset.notMem_erase l _),
      Finset.insert_erase meml]
  have r1 : (∑ x ∈ S,(x-o)) = -b := by
    have e := raw 1
    rw [pow_one,show (∑ x ∈ S,(x-o)^1) = ∑ x ∈ S,(x-o) by simp,
      show (∑ x ∈ Cᶜ,(x-o)^1) = ∑ x ∈ Cᶜ,(x-o) by simp,
      original_column_complement_sum C hC] at e
    linear_combination e
  have r2 : (∑ x ∈ S,(x-o)^2) = complementP2 C-b^2 := by
    unfold complementP2 o
    have e := raw 2
    unfold o at e
    linear_combination e
  have r3 : (∑ x ∈ S,(x-o)^3) = complementP3 C-b^3 := by
    unfold complementP3 o
    have e := raw 3
    unfold o at e
    linear_combination e
  have mean : omittedCenter S = o-d := by
    have e := r1
    rw [Finset.sum_sub_distrib,Finset.sum_const,sz,nsmul_eq_mul] at e
    have h : (∑ x ∈ S,x) = 5*o-b := by linear_combination e
    unfold d
    rw [omittedCenter,h]
    field_simp [(by decide : (5 : K) ≠ 0)]
  calc
    L.p3 = ∑ x : ↥S, (x.val-omittedCenter S)^3 :=
          Equiv.sum_comp L.listing (fun x => (x.val-omittedCenter S)^3)
    _ = ∑ x ∈ S,(x-omittedCenter S)^3 :=
          Finset.sum_coe_sort S (fun x => (x-omittedCenter S)^3)
    _ = (∑ x ∈ S,(x-o)^3)+(3*d)*(∑ x ∈ S,(x-o)^2)+
        (3*d^2)*(∑ x ∈ S,(x-o))+5*d^3 := by
      rw [mean,Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
      rw [show 5*d^3 = ∑ _ ∈ S,d^3 by rw [Finset.sum_const,sz,nsmul_eq_mul,Nat.cast_ofNat],
        ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ => by ring
    _ = _ := by
      unfold d
      rw [r1,r2,r3,div_eq_mul_inv,
        show (5 : K)⁻¹ = 9 from inv_eq_of_mul_eq_one_right (by decide)]
      have cub : (5 : K)*9^3-3*9^2-3*9-1 = -3 := by decide
      have cross : (3 : K)*9 = 5 := by decide
      linear_combination b^3*cub + b*complementP2 C*cross

/-- The third centered physical derivative moment for an affine restriction
on the original N; s,p retain exactly the original three centered entries. -/
theorem nonconstant_affine_centered_M3
    (C N : Finset K) (sep : Disjoint C N) (x y z o u v : K)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) (hN : N = {x,y,z})
    (affine : ∀ t ∈ N, keyRootValue C t = u*(t-o)+v) :
    let a := x-o
    let b := y-o
    let c := z-o
    let s := a+b+c
    let p := a*b+a*c+b*c
    physicalOmissionWeight C N x*a^3+physicalOmissionWeight C N y*b^3+
      physicalOmissionWeight C N z*c^3 = (s^2-p)*u+s*v := by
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
  obtain ⟨_,_,_,m3,m4⟩ := low_moments a b c (1 : K)
    (distinct x y hxy) (distinct x z hxz) (distinct y z hyz)
  dsimp only
  rw [physicalOmissionWeight,physicalOmissionWeight,physicalOmissionWeight,
    dx,dy,dz,affine x nx,affine y ny,affine z nz]
  simp only [moment,div_eq_mul_inv,one_mul] at m3 m4 ⊢
  change _ = ((a+b+c)^2-(a*b+a*c+b*c))*u+(a+b+c)*v
  linear_combination u*m4+v*m3

theorem nonconstant_cubic_moment_obstruction
    (C N : Finset K) (sep : Disjoint C N) (x y z u v P3 scale : K)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) (hN : N = {x,y,z})
    (hs : scale ≠ 0)
    (affine : ∀ t ∈ N,keyRootValue C t = u*(t-originalColumnMean C)+v)
    (zero :
      let o := originalColumnMean C
      let Q (b : K) := complementP3 C+5*b*complementP2 C-3*b^3
      scale*P3*(physicalOmissionWeight C N x*Q (x-o)+
        physicalOmissionWeight C N y*Q (y-o)+physicalOmissionWeight C N z*Q (z-o)) = 0) :
    let o := originalColumnMean C
    let a := x-o
    let b := y-o
    let c := z-o
    let s := a+b+c
    let p := a*b+a*c+b*c
    P3*(5*complementP2 C*u-3*((s^2-p)*u+s*v)) = 0 := by
  let o := originalColumnMean C
  obtain ⟨m0,m1,_⟩ := nonconstant_affine_centred_moments C N sep x y z o u v
    hxy hxz hyz hN affine
  have m3 := nonconstant_affine_centered_M3 C N sep x y z o u v hxy hxz hyz hN affine
  have hz := (mul_eq_zero.mp (show scale * _ = 0 from by
    simpa only [mul_assoc] using zero)).resolve_left hs
  dsimp only at m0 m1 m3 hz
  simp only [pow_zero,pow_one,mul_one] at m0 m1
  dsimp only
  linear_combination hz - P3*complementP3 C*m0-5*P3*complementP2 C*m1+3*P3*m3

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.ConstantRows
