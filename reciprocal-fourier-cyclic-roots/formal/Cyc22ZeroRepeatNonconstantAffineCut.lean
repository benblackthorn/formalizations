module

public import Cyc22ZeroRepeatThreePairedMain
public import Cyc22ZeroRepeatFrameMoments

open Legendre.Kary.Signed.C22PrimeNewton renaming F → K

set_option autoImplicit false

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.ConstantRows

open Polynomial
open Legendre.Kary.Signed.C22PrimeNewton (primeFact)
open RF.CyclicRootRoles.At22.ZeroRepeat
attribute [local instance] primeFact

private theorem three_no_quad
    (x y z fₓ fᵧ f𝓏 : K) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (zero : fₓ/((x-y)*(x-z))+fᵧ/((y-x)*(y-z))+f𝓏/((z-x)*(z-y)) = 0) :
    ∃ u v : K, fₓ = u*x+v ∧ fᵧ = u*y+v ∧ f𝓏 = u*z+v := by
  let d := (x-y)*(x-z)*(y-z)
  have nx := sub_ne_zero.mpr hxy
  have ny := sub_ne_zero.mpr hxz
  have nz := sub_ne_zero.mpr hyz
  have ax : d*(fₓ/((x-y)*(x-z))) = fₓ*(y-z) := by
    dsimp [d]
    field_simp [nx,ny]
  have ay : d*(fᵧ/((y-x)*(y-z))) = -fᵧ*(x-z) := by
    dsimp [d]
    field_simp [sub_ne_zero.mpr hxy.symm,nz]; ring
  have az : d*(f𝓏/((z-x)*(z-y))) = f𝓏*(x-y) := by
    dsimp [d]
    field_simp [sub_ne_zero.mpr hxz.symm,sub_ne_zero.mpr hyz.symm]; ring
  have cut : fₓ*(y-z)-fᵧ*(x-z)+f𝓏*(x-y) = 0 := by
    calc
      _ = d*(fₓ/((x-y)*(x-z))+fᵧ/((y-x)*(y-z))+f𝓏/((z-x)*(z-y))) := by
        rw [mul_add,mul_add,ax,ay,az]
        ring
      _ = _ := by rw [zero,mul_zero]
  let u := (fₓ-fᵧ)/(x-y)
  let v := fₓ-u*x
  have rel : u*(x-y) = fₓ-fᵧ := div_mul_cancel₀ _ nx
  have relz : u*(x-z) = fₓ-f𝓏 := by
    unfold u
    rw [div_mul_eq_mul_div]
    apply (div_eq_iff nx).mpr
    linear_combination cut
  refine ⟨u,v,?_,?_,?_⟩ <;> unfold v
  · ring
  · linear_combination rel
  · linear_combination relz

/-- Fixed ordered triple, on the actual original column keys. -/
@[expose] noncomputable def physicalOmissionWeight (C N : Finset K) (l : K) : K :=
  keyRootValue C l / (keyRootPoly N).derivative.eval l

/-- The original first two normalized weighted grades in the no-repeat
nonconstant branch. They force the actual column remainder to be affine
and the actual minority row mean to equal its original centering point. -/
theorem nonconstant_affine_and_midpoint_of_same_weights
    (C N : Finset K) (sep : Disjoint C N) (x y z oC δ scale g : K)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) (hN : N = {x,y,z})
    (hscale : scale ≠ 0)
    (nonconstant : ¬ ∃ v : K, ∀ t ∈ N, keyRootValue C t = v)
    (g0 : scale*physicalOmissionWeight C N z + scale*physicalOmissionWeight C N y +
      scale*physicalOmissionWeight C N x = 0)
    (g1 : (scale*physicalOmissionWeight C N z)*(g+δ*(z-oC)) +
      (scale*physicalOmissionWeight C N y)*(g+δ*(y-oC)) +
      (scale*physicalOmissionWeight C N x)*(g+δ*(x-oC)) = 0) :
    δ = 0 ∧ ∃ u v : K, u ≠ 0 ∧ ∀ t ∈ N, keyRootValue C t = u*t+v := by
  let A := physicalOmissionWeight C N x
  let B := physicalOmissionWeight C N y
  let D := physicalOmissionWeight C N z
  have dx : (keyRootPoly N).derivative.eval x = (x-y)*(x-z) :=
    three_key_derivative C N sep y z x hyz hxy.symm hxz.symm
      (by rw [hN]; ext t; simp [or_left_comm,or_comm])
  have dy : (keyRootPoly N).derivative.eval y = (y-x)*(y-z) :=
    three_key_derivative C N sep x z y hxz hxy hyz.symm
      (by rw [hN]; ext t; simp [or_comm])
  have dz : (keyRootPoly N).derivative.eval z = (z-x)*(z-y) :=
    three_key_derivative C N sep x y z hxy hxz hyz hN
  have M0 : A+B+D = 0 := by
    apply (mul_eq_zero.mp _).resolve_left hscale
    change scale*(A+B+D) = 0
    linear_combination g0
  have reads :
      keyRootValue C x/((x-y)*(x-z))+keyRootValue C y/((y-x)*(y-z))+
        keyRootValue C z/((z-x)*(z-y)) = 0 := by
    simpa only [A,B,D,physicalOmissionWeight,dx,dy,dz] using M0
  obtain ⟨u,v,ex,ey,ez⟩ := three_no_quad x y z _ _ _ hxy hxz hyz reads
  have affine : ∀ t ∈ N, keyRootValue C t = u*t+v := by
    intro t ht
    rw [hN] at ht
    simp only [Finset.mem_insert,Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl <;> assumption
  have un : u ≠ 0 := by
    intro h
    exact nonconstant ⟨v,fun t ht => by simpa [h] using affine t ht⟩
  have M1 : A*x+B*y+D*z = u := by
    obtain ⟨_,m1,m2,_,_⟩ := low_moments x y z (1 : K) hxy hxz hyz
    simp only [A,B,D,physicalOmissionWeight,dx,dy,dz,ex,ey,ez,div_eq_mul_inv]
    simp only [moment,one_mul,pow_one,div_eq_mul_inv] at m1 m2
    linear_combination u*m2+v*m1
  have mid : scale*δ*u = 0 := by
    change (scale*D)*(g+δ*(z-oC))+(scale*B)*(g+δ*(y-oC))+
      (scale*A)*(g+δ*(x-oC)) = 0 at g1
    linear_combination g1-scale*(g-δ*oC)*M0-scale*δ*M1
  exact ⟨(mul_eq_zero.mp ((mul_eq_zero.mp mid).resolve_right un)).resolve_left hscale,
    u,v,un,affine⟩

/-- Exact inlet from absolute coefficients 11 and 12 of the actual paired
polynomial. The per-pair inputs are the actual calibrated grade outputs,
with omitted addresses z,y,x, not an abstract skew-type assumption. -/
theorem nonconstant_affine_and_midpoint_of_absolute_grades
    (C N : Finset K) (sep : Disjoint C N) (x y z oC δ scale g : K)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) (hN : N = {x,y,z})
    (hscale : scale ≠ 0)
    (nonconstant : ¬ ∃ v : K, ∀ t ∈ N, keyRootValue C t = v)
    (row : Fin 5 → K) (H : Fin 3 → K) (oR halfGap : K)
    (grades :
      let P (i j : K) := expPairMainAfter row H (oR+δ+halfGap) (oR+δ-halfGap) i j
      let Q (i j l : K) :=
        (P i j).coeff 11 = scale*physicalOmissionWeight C N l ∧
        (P i j).coeff 12 = (scale*physicalOmissionWeight C N l)*(g+δ*(l-oC))
      Q x y z ∧ Q x z y ∧ Q y z x)
    (zero :
      let P := expPairedMainAfter row H (![x,y,z] : Fin 3 → K) (oR+δ+halfGap) (oR+δ-halfGap)
      P.coeff 11 = 0 ∧ P.coeff 12 = 0) :
    δ = 0 ∧ ∃ u v : K, u ≠ 0 ∧ ∀ t ∈ N, keyRootValue C t = u*t+v := by
  obtain ⟨gxy,gxz,gyz⟩ := grades
  obtain ⟨h11,h12⟩ := zero
  apply nonconstant_affine_and_midpoint_of_same_weights C N sep x y z oC δ scale g
    hxy hxz hyz hN hscale nonconstant
  · simpa [expPairedMainAfter,coeff_add,gxy.1,gxz.1,gyz.1] using h11
  · simpa [expPairedMainAfter,coeff_add,gxy.2,gxz.2,gyz.2] using h12

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.ConstantRows
