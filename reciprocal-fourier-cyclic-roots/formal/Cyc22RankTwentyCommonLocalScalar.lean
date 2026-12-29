module

public import Mathlib.Algebra.Ring.Hom.Defs
public import Mathlib.Algebra.Field.Basic

public section

/-! Common-scalar comparison for two integral coefficient words. The source primitivity supplies
one invertible coordinate, so the ambient scalar is represented in the local ring. Target
primitivity then says exactly that this local scalar has nonzero residue, hence is a local unit.
No claim that an arbitrary nonzero field scalar has nonzero residue is made. -/

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

/-- A primitive source and a common scalar in the fraction field
suffice for local integrality of the scalar. Its residue is nonzero
if and only if the target word is primitive. -/
theorem c22_common_local_scalar_of_primitive_source
    {R K k ι : Type*} [CommRing R] [Field K] [Field k]
    (φ : R →+* K) (hφ : Function.Injective φ) (ρ : R →+* k)
    (hUnit : ∀ a : R, ρ a ≠ 0 → IsUnit a)
    (u v : ι → R) (s : K) (hScale : ∀ i, φ (v i) = s * φ (u i))
    (hu : ∃ i, ρ (u i) ≠ 0) :
    ∃ c : R, φ c = s ∧ (∀ i, v i = c * u i) ∧
      (ρ c ≠ 0 ↔ ∃ i, ρ (v i) ≠ 0) := by
  obtain ⟨i, hi⟩ := hu
  obtain ⟨j, hj⟩ := isUnit_iff_exists_inv.mp (hUnit (u i) hi)
  let c := v i * j
  have hInv : φ (u i) * φ j = 1 := by rw [← map_mul, hj, map_one]
  have hc : φ c = s := by
    change φ (v i * j) = s
    rw [map_mul, hScale i, mul_assoc, hInv, mul_one]
  have hRead (t : ι) : v t = c * u t := by
    apply hφ
    rw [hScale t, map_mul, hc]
  refine ⟨c, hc, hRead, ?_⟩
  constructor
  · intro hNonzero
    refine ⟨i, ?_⟩
    rw [hRead i, map_mul]
    exact mul_ne_zero hNonzero hi
  · intro hTarget hZero
    obtain ⟨t, ht⟩ := hTarget
    apply ht
    rw [hRead t, map_mul, hZero, zero_mul]

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
