module

public import Mathlib.RingTheory.Finiteness.Defs
public import Mathlib.RingTheory.Ideal.Operations
public import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic

import Mathlib.RingTheory.Nakayama

public section

namespace RF.CyclicRootRoles.At22.LocalAlgebra

/-- Lift equality modulo a parameter that is regular on the larger quotient. -/
theorem eq_of_regular_parameter {A : Type*} [CommRing A] [IsLocalRing A]
    {I J : Ideal A} {t : A} (hI : I.FG) (ht : t ∈ IsLocalRing.maximalIdeal A)
    (hJI : J ≤ I) (hmod : I ≤ J ⊔ Ideal.span ({t} : Set A))
    (hreg : ∀ a : A, t * a ∈ I → a ∈ I) : I = J := by
  have hJac : Ideal.span ({t} : Set A) ≤ Ring.jacobson A := by
    rw [IsLocalRing.ringJacobson_eq_maximalIdeal A]
    exact (Ideal.span_singleton_le_iff_mem _).mpr ht
  have hStep : I ≤ J ⊔ Ideal.span ({t} : Set A) • I := by
    rw [Ideal.smul_eq_mul]
    intro x hx
    obtain ⟨y, hy, z, hz, hsum⟩ := Submodule.mem_sup.mp (hmod hx)
    have hzI : z ∈ I := by
      apply (I.add_mem_iff_right (hJI hy)).mp
      rwa [hsum]
    obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.mp hz
    have hta : t * a = z := (mul_comm t a).trans ha
    have haI : a ∈ I := hreg a (by rwa [hta])
    exact Submodule.mem_sup.mpr
      ⟨y, hy, z, Ideal.mem_span_singleton_mul.mpr ⟨a, haI, hta⟩, hsum⟩
  exact le_antisymm (Submodule.le_of_le_smul_of_le_jacobson hI hJac hStep) hJI

/-- An ideal whose classes generate the cotangent space is the maximal ideal. -/
theorem maximal_ideal_eq_of_le_cotangent {A : Type*} [CommRing A] [IsLocalRing A]
    {J : Ideal A} (hm : (IsLocalRing.maximalIdeal A).FG)
    (hJ : J ≤ IsLocalRing.maximalIdeal A)
    (h : IsLocalRing.maximalIdeal A ≤ J ⊔ (IsLocalRing.maximalIdeal A) ^ 2) :
    J = IsLocalRing.maximalIdeal A := by
  have hJac : IsLocalRing.maximalIdeal A ≤ Ring.jacobson A :=
    le_of_eq (IsLocalRing.ringJacobson_eq_maximalIdeal A).symm
  have hStep : IsLocalRing.maximalIdeal A ≤
      J ⊔ IsLocalRing.maximalIdeal A • IsLocalRing.maximalIdeal A := by
    simpa only [Ideal.smul_eq_mul, pow_two] using h
  exact le_antisymm hJ (Submodule.le_of_le_smul_of_le_jacobson hm hJac hStep)

end RF.CyclicRootRoles.At22.LocalAlgebra
