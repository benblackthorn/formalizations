module

public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Algebra.Module.Torsion.Free
public import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.Algebra.Group.Units.Basic

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.MarkedFiniteModel

open Polynomial

variable {k A : Type*} [Field k] [CommRing A] [Algebra k[X] A]

/-- Regularity of the parameter in the actual marked local ring implies
torsion-freeness over the whole polynomial PID, not just absence of X-torsion. -/
theorem atPrime_torsionFree_of_parameter (p : Ideal A) [p.IsPrime]
    (hat : ∀ f : k[X], algebraMap k[X] A f ∈ p ↔ f.eval 0 = 0)
    (hreg : ∀ y : Localization.AtPrime p,
      algebraMap k[X] (Localization.AtPrime p) X * y = 0 → y = 0) :
    Module.IsTorsionFree k[X] (Localization.AtPrime p) := by
  have hpow (m : ℕ) (y : Localization.AtPrime p)
      (hy : algebraMap k[X] (Localization.AtPrime p) X ^ m * y = 0) : y = 0 := by
    induction m with
    | zero => simpa only [pow_zero, one_mul] using hy
    | succ m ih =>
      rw [pow_succ', mul_assoc] at hy
      exact ih (hreg _ hy)
  apply Module.IsTorsionFree.of_smul_eq_zero
  intro f y hy
  by_cases hf : f = 0
  · exact Or.inl hf
  obtain ⟨g, hfg, hg⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd f hf 0
  have hg' : algebraMap k[X] A g ∉ p := by
    intro hmem
    exact hg (dvd_iff_isRoot.mpr ((hat g).mp hmem))
  have hu : IsUnit (algebraMap k[X] (Localization.AtPrime p) g) := by
    rw [IsScalarTower.algebraMap_apply k[X] A (Localization.AtPrime p)]
    exact (IsLocalization.AtPrime.isUnit_to_map_iff _ p _).mpr hg'
  rw [map_zero, sub_zero] at hfg
  rw [Algebra.smul_def, hfg, map_mul, map_pow, mul_assoc] at hy
  have hz := hpow _ _ hy
  exact Or.inr (hu.mul_left_cancel (hz.trans (mul_zero _).symm))

end Legendre.Kary.Signed.Laurent.FourierNewton.MarkedFiniteModel
