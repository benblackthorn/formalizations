module

public import Cyc22DigitsLabelCentralFlatJetThrough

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

open C22Digits.Center (scale_ne)

/-- Cross product of a secant ray with the scaled signed face. -/
abbrev secantWord (q : C22ProjectiveRoot) (d : Bool) (y : Labels) (r s : F) :=
  axle (ray y r s) (face q d (point y r))

variable (q : C22ProjectiveRoot) (d : Bool) {y : Labels} {T : Keys} {r s : F}

theorem steady_normal (y : Labels) (r : F) : SteadyVec q (normal y r) :=
  SteadyVec.axis (steady_ones q) (steady_point q y r)

theorem steady_secant (y : Labels) (r s : F) : SteadyVec q (secantWord q d y r s) :=
  SteadyVec.axis (steady_ray q y r s) (steady_face d (steady_point q y r))

theorem secant_read (hn : br (ray y r s) (point y r) ones ≠ 0) (x : F) :
    residual q (tone d) y (secantWord q d y r s) x = 0 ↔ incident y r s x := by
  have hz : residual q (tone d) y (secantWord q d y r s) r = 0 := by
    rw [residual,← face_value]
    exact (axle_kills _ _).2
  have he := ray_clear q d y (secantWord q d y r s) r x
  rw [hz,sub_zero] at he
  rw [he,mul_eq_zero,or_iff_right (scale_ne q (tone_ne d))]
  exact face_parallel q d (solid_ray y r x) (solid_ray y r s) (solid_point y r) hn

theorem quiet_secant (hn : br (ray y r s) (point y r) ones ≠ 0)
    (he : ∀ x ∈ T, incident y r s x) : Quiet q d y T (secantWord q d y r s) := by
  refine ⟨?_,fun x hx => (secant_read q d hn x).mpr (he x hx)⟩
  intro hz
  have hh : act ones (secantWord q d y r s) ≠ 0 := face_center q d hn
  exact hh (by rw [hz,act_vanish])

/-- Every admitted pair has a steady witness; no claim that
every scalar multiple of a witness is steady is required. -/
theorem geometric_witness (hy : Clean y) (ht : T.card = 3)
    (p : Coupled y T ∨ Secant y T) :
    ∃ z, Quiet q d y T z ∧ SteadyVec q z := by
  rcases p with hc|⟨r,_,s,_,hn,he⟩
  · obtain ⟨r,hr,hn⟩ := anchor hy ht
    exact ⟨_,quiet_normal q d hc hr hn,steady_normal q y r⟩
  · exact ⟨_,quiet_secant q d hn he,steady_secant q d y r s⟩

theorem geometric_gate (b c : Bool) (h : F) (hy : Clean y) (ht : T.card = 3) :
    (pairedRow b T (Sites y),physicalColumn (c,h,d)) ∈ sectorMasks q 2 ↔
      Coupled y T ∨ Secant y T := by
  rw [plain_gate q b c h d ht hy]
  constructor
  · rintro ⟨_,p⟩
    exact p.branches
  · intro p
    obtain ⟨z,hz,_⟩ := geometric_witness q d hy ht p
    exact ⟨z,hz⟩

end TripleJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
