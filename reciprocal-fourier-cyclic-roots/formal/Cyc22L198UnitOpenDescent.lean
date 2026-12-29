module

public import Cyc22L198Graph
import Mathlib.Algebra.Group.Units.Basic

public section

namespace RF.CyclicRootRoles.At22

/-- In any test algebra where the original two open coordinates map to
units, the raw and saturated graph ideals give exactly the same
relations. This does not assume that the test algebra is reduced. -/
theorem graphClosure_le_ker_iff_of_units
    {A : Type*} [CommRing A] (F : Ambient →+* A)
    (h : Weight) (i : G) (m : Mark)
    (he : IsUnit (F epsVar)) (hg : IsUnit (F gVar)) :
    graphClosure h i m ≤ RingHom.ker F ↔ graphIdeal h i m ≤ RingHom.ker F := by
  constructor
  · intro sat p hp
    apply sat
    apply Ideal.subset_span
    change ∃ n : ℕ, (epsVar * gVar) ^ n * p ∈ graphIdeal h i m
    exact ⟨0, by simpa only [pow_zero, one_mul] using hp⟩
  · intro raw
    apply Ideal.span_le.mpr
    intro p hp
    change (∃ n : ℕ, (epsVar * gVar) ^ n * p ∈ graphIdeal h i m) at hp
    obtain ⟨n, hn⟩ := hp
    have vanish : F ((epsVar * gVar)^n * p) = 0 := raw hn
    change F p = 0
    apply ((he.mul hg).pow n).mul_left_cancel
    simpa only [map_mul, map_pow, mul_zero] using vanish

end RF.CyclicRootRoles.At22
