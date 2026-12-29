module

public import RFSVSpecialQuotient
public import Mathlib.Algebra.Algebra.Tower

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.MarkedFiniteModel.Special

open Polynomial

variable {k : Type*} [Field k]

theorem scalar_C (A : Type*) [CommRing A] [Algebra k A] [Algebra k[X] A]
    [IsScalarTower k k[X] A] (c : k) :
    algebraMap k[X] A (C c) = algebraMap k A c :=
  (IsScalarTower.algebraMap_apply k k[X] A c).symm

variable {A : Type*} [CommRing A] [Algebra k A] [Algebra k[X] A] [IsScalarTower k k[X] A]

theorem level_value (ε : k) (α : AtLevel ε A →ₐ[k] k) (f : k[X]) :
    α (reduceAt ε A (algebraMap k[X] A f)) = f.eval ε := by
  have h := fix_coeff ((reduceAt ε A).comp (algebraMap k[X] A)) ε (reduce_parameter ε A) f
  rw [RingHom.comp_apply, RingHom.comp_apply, scalar_C] at h
  rw [← h]
  exact α.commutes (f.eval ε)

/-- A point over ε is a character on the actual quotient by t−ε. -/
theorem level_character (ε : k) (f : A →+* k)
    (hf : ∀ s : k[X], f (algebraMap k[X] A s) = s.eval ε) :
    ∃ α : AtLevel ε A →ₐ[k] k, ∀ x, α (reduceAt ε A x) = f x := by
  have h : baseIdeal ε A ≤ RingHom.ker f := by
    apply (Ideal.span_singleton_le_iff_mem _).mpr
    rw [RingHom.mem_ker, hf, eval_sub, eval_X, eval_C, sub_self]
  let g := Ideal.Quotient.lift _ f (fun _ a => RingHom.mem_ker.mp (h a))
  have hc (c : k) : g (algebraMap k (AtLevel ε A) c) = algebraMap k k c := by
    change f (algebraMap k A c) = c
    rw [← scalar_C, hf, eval_C]
  exact ⟨{ g with commutes' := hc }, fun _ => rfl⟩

end Legendre.Kary.Signed.Laurent.FourierNewton.MarkedFiniteModel.Special
