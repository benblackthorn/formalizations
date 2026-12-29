module

import RFT41LogPresentation
public import RFAffineRows

public section

open CyclicLocalizationFragment.LogChart renaming inv_unique → same_inverse

namespace Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Decone

open Module LocalChart

variable {I E : Type*} [Fintype I] [DecidableEq I] [AddCommGroup E] [Module ℂ E]
  [FiniteDimensional ℂ E] {L : I → Module.Dual ℂ E}
  {S : Type*} [CommRing S] [Algebra ℂ S]

variable {α : Dual ℂ E} {η : I → ℂ}

omit [DecidableEq I] [FiniteDimensional ℂ E] in
theorem normal_ext (p q : Normal L α η S) (hz : p.z = q.z) (hh : p.h = q.h) :
    p = q := by
  cases p
  cases q
  cases hz
  cases hh
  rfl

omit [DecidableEq I] [FiniteDimensional ℂ E] in
theorem normal_unique (p q : Normal L α η S) (hz : p.z = q.z) : p = q := by
  refine normal_ext p q hz ?_
  funext i
  have h := p.reciprocal i
  rw [hz] at h
  exact same_inverse h (q.reciprocal i)

variable {A : Type*} [CommRing A] [Algebra ℂ A] (f : S →ₐ[ℂ] A)

/-- Transport normalized coordinates and reciprocal values along an algebra map. -/
noncomputable abbrev changeNormal (p : Normal L α η S) : Normal L α η A where
  z := f.toLinearMap.comp p.z
  h := f ∘ p.h
  gauge := by
    change f (p.z α) = 1
    rw [p.gauge, map_one]
  reciprocal i := by
    change f (p.z (L i)) * f (p.h i) = 1
    rw [← map_mul, p.reciprocal, map_one]
  critical := by
    apply LinearMap.ext
    intro y
    rw [← form_map, p.critical, LinearMap.zero_apply, LinearMap.zero_apply, map_zero]

omit [DecidableEq I] [FiniteDimensional ℂ E] in
theorem change_z (p : Normal L α η S) (g : Dual ℂ E) :
    (changeNormal f p).z g = f (p.z g) := rfl

omit [DecidableEq I] [FiniteDimensional ℂ E] in
theorem change_h (p : Normal L α η S) (i : I) : (changeNormal f p).h i = f (p.h i) := rfl

end Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Decone
