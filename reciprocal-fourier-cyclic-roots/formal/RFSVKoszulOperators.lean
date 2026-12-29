module

public import Mathlib.LinearAlgebra.CliffordAlgebra.Contraction

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.MarkedFiniteModel.Koszul

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- The Koszul differential on the exterior algebra as a single free module. -/
noncomputable abbrev delta (f : M →ₗ[R] R) :
    ExteriorAlgebra R M →ₗ[R] ExteriorAlgebra R M :=
  CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm R M)) f

theorem delta_sq (f : M →ₗ[R] R) (x : ExteriorAlgebra R M) : delta f (delta f x) = 0 :=
  CliffordAlgebra.contractLeft_contractLeft f x

theorem delta_generator (f : M →ₗ[R] R) (a : M) :
    delta f (ExteriorAlgebra.ι R a) = algebraMap R (ExteriorAlgebra R M) (f a) :=
  CliffordAlgebra.contractLeft_ι (0 : QuadraticForm R M) f a

theorem delta_homotopy (f : M →ₗ[R] R) (a : M) (x : ExteriorAlgebra R M) :
    delta f (ExteriorAlgebra.ι R a * x) =
      f a • x - ExteriorAlgebra.ι R a * delta f x :=
  CliffordAlgebra.contractLeft_ι_mul f a x

/-- Projection to scalars, not a choice of decomposition of the higher powers. -/
noncomputable abbrev aug (R M : Type*) [CommRing R] [AddCommGroup M] [Module R M] :
    ExteriorAlgebra R M →ₐ[R] R :=
  ExteriorAlgebra.lift R ⟨(0 : M →ₗ[R] R), by simp⟩

theorem aug_generator (a : M) : aug R M (ExteriorAlgebra.ι R a) = 0 := by
  simp [aug]

theorem aug_scalar (r : R) : aug R M (algebraMap R (ExteriorAlgebra R M) r) = r :=
  (aug R M).commutes r

/-- A scalar boundary belongs to the equation ideal, irrespective of the
degrees present in its primitive. -/
theorem aug_delta_mem (f : M →ₗ[R] R) (x : ExteriorAlgebra R M) :
    aug R M (delta f x) ∈ LinearMap.range f := by
  induction x using CliffordAlgebra.left_induction with
  | algebraMap r =>
      have h : delta f (algebraMap R (ExteriorAlgebra R M) r) = 0 :=
        CliffordAlgebra.contractLeft_algebraMap (0 : QuadraticForm R M) f r
      rw [h, map_zero]
      exact (LinearMap.range f).zero_mem
  | add x y hx hy =>
      rw [map_add, map_add]
      exact (LinearMap.range f).add_mem hx hy
  | ι_mul x a _ =>
      change aug R M (delta f (ExteriorAlgebra.ι R a * x)) ∈ LinearMap.range f
      rw [delta_homotopy, map_sub, map_smul, map_mul, aug_generator, zero_mul, sub_zero,
        smul_eq_mul, mul_comm]
      exact ⟨aug R M x • a, by rw [map_smul, smul_eq_mul]⟩

end Legendre.Kary.Signed.Laurent.FourierNewton.MarkedFiniteModel.Koszul
