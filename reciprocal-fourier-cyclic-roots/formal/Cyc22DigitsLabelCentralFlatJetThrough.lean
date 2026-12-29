module

public import Cyc22DigitsLabelCentralFlatJetCurve

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace C22Incidence.CentralFold

namespace TripleJets

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

open C22Digits.Center (scale scale_ne)
variable {q : C22ProjectiveRoot} {d : Bool} {y : Labels} {T : Keys} {r s x : F} {z : Vec ℂ}

theorem quiet_normal (q : C22ProjectiveRoot) (d : Bool) (hc : Coupled y T)
    (hr : r ∈ T) (hn : normal y r ≠ 0) :
    Quiet q d y T (normal y r) := by
  refine ⟨hn,fun x hx => ?_⟩
  have he : act ones (normal y r) = 0 := (axle_kills _ _).1
  rw [residual,he,normal_read,hc r hr x hx,mul_zero,sub_self]

theorem Quiet.at_face (p : Quiet q d y T z) (hr : r ∈ T) :
    act (face q d (point y r)) z = 0 := by
  rw [face_value]
  exact p.off r hr

theorem ray_clear (q : C22ProjectiveRoot) (d : Bool) (y : Labels) (z : Vec ℂ) (r x : F) :
    residual q (tone d) y z x - residual q (tone d) y z r =
      scale q (tone d) * act (ray y r x) z := by
  rw [ray,act_minus]
  unfold residual
  ring

theorem Quiet.ray_zero (p : Quiet q d y T z) (hr : r ∈ T) (hx : x ∈ T) :
    act (ray y r x) z = 0 := by
  have he := ray_clear q d y z r x
  rw [p.off _ hx,p.off _ hr,sub_self] at he
  exact (mul_eq_zero.mp he.symm).resolve_left (scale_ne q (tone_ne d))

theorem solid_ray (y : Labels) (r s : F) : Solid (ray y r s) :=
  Solid.sub (solid_point y s) (solid_point y r)

theorem steady_ray (q : C22ProjectiveRoot) (y : Labels) (r s : F) :
    SteadyVec q (ray y r s) :=
  SteadyVec.sub (steady_point q y s) (steady_point q y r)

theorem Quiet.through (p : Quiet q d y T z) (hr : r ∈ T) (hs : s ∈ T)
    (hn : br (ray y r s) (point y r) ones ≠ 0) (hx : x ∈ T) :
    incident y r s x := by
  have he := three_zero p.ne (p.ray_zero hr hx) (p.ray_zero hr hs) (p.at_face hr)
  have hk := (face_split q d (solid_ray y r x) (solid_ray y r s)
    (solid_point y r)).mp he
  exact collinear hn hk.1 hk.2

/-- Distinguish the two geometric branches before constructing
any coefficients. The secant branch omits the intersection. -/
theorem Quiet.branches (p : Quiet q d y T z) :
    Coupled y T ∨ Secant y T := by
  by_cases hc : Coupled y T
  · exact .inl hc
  right
  by_contra hn
  apply hc
  intro r hr s hs
  by_contra hu
  have he : br (ray y r s) (point y r) ones ≠ 0 := by rw [ray_sign]; exact neg_ne_zero.mpr hu
  exact hn ⟨r,hr,s,hs,he,fun _ hx => p.through hr hs he hx⟩

end TripleJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
