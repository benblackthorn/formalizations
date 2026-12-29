module

public import Cyc22DigitsLabelCentralFlatJetBasis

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

open C22Digits.Center (scale scale_ne scale_conj separate)

/-- Scaled signed coordinates shifted down by one. -/
abbrev face (q : C22ProjectiveRoot) (d : Bool) (k : Vec ℂ) : Vec ℂ :=
  fun i => scale q (tone d) * k i - 1

variable {q : C22ProjectiveRoot} {d : Bool} {k l x : Vec ℂ}

theorem face_value (q : C22ProjectiveRoot) (d : Bool) (k z : Vec ℂ) :
    act (face q d k) z = scale q (tone d) * act k z - act ones z := by
  unfold act face ones
  ring

theorem face_cut (q : C22ProjectiveRoot) (d : Bool) (x l k : Vec ℂ) :
    br x l (face q d k) = scale q (tone d) * br x l k - br x l ones := by
  unfold br face ones
  ring

/-- Split against conjugation at the same physical q. -/
theorem face_split (q : C22ProjectiveRoot) (d : Bool)
    (hx : Solid x) (hl : Solid l) (hk : Solid k) :
    br x l (face q d k) = 0 ↔ br x l k = 0 ∧ br x l ones = 0 := by
  rw [face_cut,sub_eq_zero]
  refine ⟨separate (scale_ne q (tone_ne d)) (scale_conj q (tone d))
    (Solid.bracket hx hl hk) (Solid.bracket hx hl solid_one),?_⟩
  rintro ⟨e,f⟩
  rw [e,f,mul_zero]

theorem face_parallel (q : C22ProjectiveRoot) (d : Bool)
    (hx : Solid x) (hl : Solid l) (hk : Solid k) (hn : br l k ones ≠ 0) :
    act x (axle l (face q d k)) = 0 ↔ axle l x = 0 := by
  rw [axle_eval,face_split q d hx hl hk]
  exact ⟨fun e => collinear hn e.1 e.2,equations_of_collinear⟩

theorem face_center (q : C22ProjectiveRoot) (d : Bool) (hn : br l k ones ≠ 0) :
    act ones (axle l (face q d k)) ≠ 0 := by
  rw [axle_eval,face_cut]
  have he : br ones l ones = 0 := by unfold br; ring
  rw [he,sub_zero,← br_rotate ones l k]
  exact mul_ne_zero (scale_ne q (tone_ne d)) hn

theorem steady_face (d : Bool) (hk : SteadyVec q k) : SteadyVec q (face q d k) :=
  fun i => Steady.sub (Steady.mul (steady_scale q (tone d)) (hk i)) (steady_one q)

end TripleJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
