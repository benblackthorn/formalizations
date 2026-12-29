module

public import Cyc22DigitsLabelCentralFlatJetAxle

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

open scoped ComplexConjugate
open C22Digits.Center (real_sign)

/-- Coordinatewise invariance under complex conjugation. -/
abbrev Solid (x : Vec ℂ) := ∀ i, conj (x i) = x i

variable {q : C22ProjectiveRoot} {k l x : Vec ℂ}

theorem solid_one : Solid ones := fun _ => map_one _

theorem solid_point (y : Labels) (r : F) : Solid (point y r) :=
  fun _ => real_sign _

theorem Solid.sub (hx : Solid x) (hk : Solid k) : Solid (x-k) := by
  intro i
  simp only [Pi.sub_apply,map_sub,hx,hk]

theorem Solid.bracket (hx : Solid x) (hl : Solid l) (hk : Solid k) :
    conj (br x l k) = br x l k := by
  simp only [br,map_add,map_sub,map_mul,hx,hl,hk]

theorem steady_ones (q : C22ProjectiveRoot) : SteadyVec q ones :=
  fun _ => steady_one q

theorem steady_point (q : C22ProjectiveRoot) (y : Labels) (r : F) :
    SteadyVec q (point y r) := fun _ => steady_sign q _

theorem SteadyVec.sub (hx : SteadyVec q x) (hk : SteadyVec q k) : SteadyVec q (x-k) :=
  fun i => Steady.sub (hx i) (hk i)

theorem SteadyVec.axis (hx : SteadyVec q x) (hk : SteadyVec q k) :
    SteadyVec q (axle x k) := by
  intro i
  fin_cases i
  · exact Steady.sub (Steady.mul (hx 1) (hk 2)) (Steady.mul (hx 2) (hk 1))
  · exact Steady.sub (Steady.mul (hx 2) (hk 0)) (Steady.mul (hx 0) (hk 2))
  · exact Steady.sub (Steady.mul (hx 0) (hk 1)) (Steady.mul (hx 1) (hk 0))

theorem swap_first (x y z : Vec ℂ) : br x y z = -br y x z := by unfold br; ring

theorem collinear {j : Vec ℂ} (hn : br l k j ≠ 0)
    (hk : br x l k = 0) (hj : br x l j = 0) : axle l x = 0 := by
  have hl : l ≠ 0 := fun e => hn (by rw [e]; simp [br])
  apply (axle_parallel hl).mpr
  refine ⟨br x k j / br l k j,fun i => ?_⟩
  have he : br l x j = 0 := by rw [swap_first,hj,neg_zero]
  have hf : br l k x = 0 := by rw [br_rotate,hk]
  apply mul_left_cancel₀ hn
  calc
    _ = br x k j * l i := by rw [populate,he,hf,zero_mul,zero_mul,add_zero,add_zero]
    _ = _ := by rw [← mul_assoc,mul_comm (br l k j) (br x k j / br l k j),div_mul_cancel₀ _ hn]

theorem equations_of_collinear {j : Vec ℂ} (hp : axle l x = 0) :
    br x l k = 0 ∧ br x l j = 0 := by
  have he (a : Vec ℂ) : br x l a = 0 := by
    rw [br_rotate a x l,br_swap,← axle_eval,hp,act_vanish,neg_zero]
  exact ⟨he _,he _⟩

end TripleJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
