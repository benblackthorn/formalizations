module

public import RFT21ParameterFibreInterface
public import Mathlib.LinearAlgebra.Dimension.Free
public import Mathlib.LinearAlgebra.Basis.Basic
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.Algebra.Polynomial.AlgebraMap

public section

/- An arbitrary lift of an actual quotient basis. The quotient
   uses exactly the scalar image of s−c, not its radical. -/
noncomputable section
namespace Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Physical.Displayed.Endpoint
namespace Comparison
open scoped BigOperators Classical
open Polynomial

variable {A B : Type} [CommRing A] [CommRing B]
variable [Algebra ℂ A] [Algebra ℂ B] [Algebra A B] [IsScalarTower ℂ A B]
variable {I J : Type} [Fintype I] [Fintype J]

/-- Parameter minus the chosen scalar. -/
abbrev gap (s : A) (c : ℂ) := s - algebraMap ℂ A c

/-- Ideal in the larger algebra setting the parameter equal to the chosen scalar. -/
abbrev cut (s : A) (c : ℂ) (B : Type) [CommRing B] [Algebra A B] :=
  Ideal.span {algebraMap A B (gap s c)}

/-- Fibre algebra over the chosen parameter value. -/
abbrev At (s : A) (c : ℂ) (B : Type) [CommRing B] [Algebra A B] :=
  B ⧸ cut s c B

/-- Specialization map to the fibre algebra. -/
abbrev read (s : A) (c : ℂ) (B : Type) [CommRing B] [Algebra ℂ B] [Algebra A B] :
    B →ₐ[ℂ] At s c B := Ideal.Quotient.mkₐ ℂ (cut s c B)

/-- Structure map of the algebra tower as a complex algebra homomorphism. -/
@[expose] def via (A B : Type) [CommRing A] [CommRing B] [Algebra ℂ A] [Algebra ℂ B]
    [Algebra A B] [IsScalarTower ℂ A B] : A →ₐ[ℂ] B where
  toRingHom := algebraMap A B
  commutes' z := (IsScalarTower.algebraMap_apply ℂ A B z).symm

/-- Polynomial evaluation at the image of the base parameter. -/
abbrev action (s : A) (B : Type) [CommRing B] [Algebra ℂ B] [Algebra A B]
    [IsScalarTower ℂ A B] : Polynomial ℂ →ₐ[ℂ] B := aeval (via A B s)

/-- The given family specializes to a complex basis of the fibre. -/
structure Frame (s : A) (c : ℂ) (v : I → B) : Prop where
  independent : ∀ a : I → ℂ, (∑ i, a i • read s c B (v i)) = 0 → ∀ i, a i = 0
  spans : ∀ x : B, ∃ a : I → ℂ, (∑ i, a i • read s c B (v i)) = read s c B x

theorem frame (s : A) (c : ℂ) (B : Type) [CommRing B] [Algebra ℂ B] [Algebra A B]
    (finite : Module.Finite ℂ (At s c B)) :
    ∃ v : Fin (Module.finrank ℂ (At s c B)) → B, Frame s c v := by
  let : Module.Finite ℂ (At s c B) := finite
  let b := Module.finBasis ℂ (At s c B)
  have lift (i : Fin (Module.finrank ℂ (At s c B))) : ∃ x, read s c B x = b i :=
    Ideal.Quotient.mkₐ_surjective (R₁:=ℂ) (cut s c B) (b i)
  let v := fun i => Classical.choose (lift i)
  have hv (i) : read s c B (v i) = b i := Classical.choose_spec (lift i)
  refine ⟨v,?_,?_⟩
  · intro a h
    simp only [hv] at h
    exact (Fintype.linearIndependent_iff.mp b.linearIndependent) a h
  · intro x
    refine ⟨fun i => b.repr (read s c B x) i,?_⟩
    simp only [hv]
    exact b.sum_repr _

theorem read_s (s : A) (c : ℂ) (B : Type) [CommRing B] [Algebra ℂ B]
    [Algebra A B] [IsScalarTower ℂ A B] :
    read s c B (via A B s) = algebraMap ℂ (At s c B) c := by
  have h : read s c B (via A B (gap s c)) = 0 := by
    change Ideal.Quotient.mk (cut s c B) (algebraMap A B (gap s c)) = 0
    have hit : algebraMap A B (gap s c) ∈ ({algebraMap A B (gap s c)} : Set B) := rfl
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span hit)
  rwa [gap,map_sub,(via A B).commutes,map_sub,(read s c B).commutes,sub_eq_zero] at h

theorem read_action (s : A) (c : ℂ) (B : Type) [CommRing B] [Algebra ℂ B]
    [Algebra A B] [IsScalarTower ℂ A B] (p : Polynomial ℂ) :
    read s c B (action s B p) = algebraMap ℂ (At s c B) (aeval c p) := by
  rw [action,← aeval_algHom_apply,read_s]
  exact aeval_algHom_apply (Deletion.Parameter.constants (At s c B)) c p

end Comparison
end Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Physical.Displayed.Endpoint
end
