module

public import Cyc22DigitsLabelCentralFlatJetHoleFace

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

/-- Two ordered phase coefficients. Keep the actual exponents;
an equality always refers to the same pair of frequencies. -/
abbrev phaseKey (u v x y : F) := u*x+v*y

/-- Exclusion of coincidences among the selected cyclic phase keys. -/
abbrev Unpaired (u v x y z : F) :=
  phaseKey u v y z ≠ phaseKey u v z x ∧ phaseKey u v y z ≠ phaseKey u v x y

/-- Exclusion of prescribed phase coincidences with reversed arguments. -/
abbrev Vacant (u v x y z : F) :=
  phaseKey u v y z ≠ phaseKey u v z y ∧ phaseKey u v y z ≠ phaseKey u v x z ∧
  phaseKey u v y z ≠ phaseKey u v y x

/-- No coordinate equals the mean of the three labels. -/
abbrev NoMiddle (y : Labels) := ∀ i, 3*y i ≠ total y

variable {u v x y z : F}

theorem cross_vacant (hu : u ≠ 0) (hv : v ≠ 0) (hd : u ≠ v)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) : Vacant u v x y z := by
  refine ⟨?_,?_,?_⟩
  · intro he
    apply mul_ne_zero (sub_ne_zero.mpr hd) (sub_ne_zero.mpr hyz)
    calc
      _ = phaseKey u v y z - phaseKey u v z y := by unfold phaseKey; ring
      _ = 0 := sub_eq_zero.mpr he
  · intro he
    exact hxy (mul_left_cancel₀ hu (add_right_cancel he).symm)
  · intro he
    exact hxz (mul_left_cancel₀ hv (add_left_cancel he).symm)

/-- If the two positive exponents collide across one pair
of coefficients and the negative ones collide across that
same pair, the shared label is the midpoint. -/
theorem double_hit (hu : u ≠ 0) (hxy : x ≠ y)
    (hp : phaseKey u v y z = phaseKey u v z x)
    (hn : phaseKey u v z y = phaseKey u v x z) : 3*z = x+y+z := by
  have hv : u+v = 0 := by
    apply mul_right_cancel₀ (sub_ne_zero.mpr hxy.symm)
    calc
      _ = (phaseKey u v y z - phaseKey u v z x) +
          (phaseKey u v z y - phaseKey u v x z) := by unfold phaseKey; ring
      _ = 0*(y-x) := by rw [hp,hn]; ring
  have he : v = -u := by
    calc
      _ = u+v-u := by ring
      _ = -u := by rw [hv,zero_sub]
  apply mul_left_cancel₀ hu
  calc
    _ = u*(x+y+z) - (phaseKey u v y z - phaseKey u v z x) := by
      rw [he]
      unfold phaseKey
      ring
    _ = _ := by rw [hp,sub_self,sub_zero]

/-- Different collision partners are even more restrictive:
their sum gives a midpoint without solving for a ratio. -/
theorem split_hit (hv : v ≠ 0)
    (hp : phaseKey u v y z = phaseKey u v z x)
    (hn : phaseKey u v z y = phaseKey u v y x) : 3*x = x+y+z := by
  apply mul_left_cancel₀ hv
  calc
    _ = v*(x+y+z) - ((phaseKey u v y z - phaseKey u v z x) +
        (phaseKey u v z y - phaseKey u v y x)) := by unfold phaseKey; ring
    _ = _ := by rw [hp,hn]; ring

theorem isolated (hu : u ≠ 0) (hv : v ≠ 0)
    (hxy : x ≠ y) (hxz : x ≠ z)
    (hx : 3*x ≠ x+y+z) (hy : 3*y ≠ x+y+z) (hz : 3*z ≠ x+y+z) :
    Unpaired u v x y z ∨ Unpaired u v x z y := by
  by_cases he : phaseKey u v y z = phaseKey u v z x
  · right
    exact ⟨fun e => hx (split_hit hv he e),fun e => hz (double_hit hu hxy he e)⟩
  by_cases hf : phaseKey u v y z = phaseKey u v x y
  · right
    have he' : phaseKey v u z y = phaseKey v u y x := by
      simpa only [phaseKey,add_comm] using hf
    have hs : x+z+y = x+y+z := by ring
    constructor
    · intro e
      have e' : phaseKey v u y z = phaseKey v u x y := by
        simpa only [phaseKey,add_comm] using e
      exact hy ((double_hit hv hxz he' e').trans hs)
    · intro e
      have e' : phaseKey v u y z = phaseKey v u z x := by
        simpa only [phaseKey,add_comm] using e
      exact hx ((split_hit hu he' e').trans hs)
  exact Or.inl ⟨he,hf⟩

end TripleJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
