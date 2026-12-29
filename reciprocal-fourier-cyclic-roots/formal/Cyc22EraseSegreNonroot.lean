module

import Mathlib.Analysis.Complex.Polynomial.Basic
public import Cyc22EraseSegreShift
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Polynomial.Roots

public section

/- The interior is compared over commutative ℂ-algebras, not only points. -/
noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Plane.Interior
open scoped BigOperators Classical

variable {S R : Type} [CommRing S] [Algebra ℂ S] [CommRing R] [Algebra ℂ R]

theorem avoid_value (x : S) [Module.Finite ℂ S] :
    ∃ (P : Polynomial ℂ) (a : ℂ), P.Monic ∧ Polynomial.aeval x P = 0 ∧
      a ≠ 0 ∧ Polynomial.aeval a P ≠ 0 := by
  obtain ⟨P,mon,hp⟩ := IsIntegral.of_finite (R := ℂ) x
  obtain ⟨a,ha⟩ := Infinite.exists_notMem_finset (insert (0 : ℂ) P.roots.toFinset)
  refine ⟨P,a,mon,hp,fun e => ha (Finset.mem_insert.mpr (Or.inl e)),?_⟩
  intro h
  apply ha
  apply Finset.mem_insert.mpr
  right
  apply Multiset.mem_toFinset.mpr
  apply (Polynomial.mem_roots mon.ne_zero).mpr
  rw [Polynomial.aeval_def] at h
  exact h

theorem kill_at {x : S} {P : Polynomial ℂ} {a : ℂ}
    (ann : Polynomial.aeval x P = 0) (good : Polynomial.aeval a P ≠ 0)
    (r : S →ₐ[ℂ] R) (hr : r x = algebraMap ℂ R a) : (1 : R) = 0 := by
  let e : ℂ →ₐ[ℂ] R := { toRingHom := algebraMap ℂ R, commutes' := fun _ => rfl }
  have h : e (Polynomial.aeval a P) = 0 := by
    rw [← Polynomial.aeval_algHom_apply]
    change Polynomial.aeval (algebraMap ℂ R a) P = 0
    rw [← hr,Polynomial.aeval_algHom_apply,ann,map_zero]
  calc
    (1 : R) = e ((Polynomial.aeval a P)⁻¹ * Polynomial.aeval a P) := by
      rw [inv_mul_cancel₀ good,map_one]
    _ = 0 := by rw [map_mul,h,mul_zero]

theorem invert_from_fibre (z : S) (trivial : (1 : Fibre z) = 0) :
    ∃ y : S, y * z = 1 := by
  obtain ⟨y,e⟩ := multiple_of_zero z 1 (by rw [map_one]; exact trivial)
  exact ⟨y,by rw [mul_comm]; exact e.symm⟩

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Plane.Interior
end
