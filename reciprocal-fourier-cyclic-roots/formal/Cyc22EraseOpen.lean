module

public import Cyc22LengthTerms
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic

public section

/- On a finite compact fibre, restriction to a distinguished open
   is onto. No assertion that the ambient algebra is reduced. -/
noncomputable section
namespace Cyc22.LengthInterface.Erasure
open scoped BigOperators Classical
open scoped Classical

variable {S C : Type} [CommRing S] [Algebra ℂ S] [CommRing C] [Algebra ℂ C]

/-- Unit, denominator and torsion conditions for restriction to a principal open. -/
structure Principal (r : S →ₐ[ℂ] C) (g : S) : Prop where
  unit : ∃ d : C, d * r g = 1
  denominator : ∀ y : C, ∃ (x : S) (n : ℕ), r x = r g ^ n * y
  clear : ∀ x : S, r x = 0 → ∃ n : ℕ, g ^ n * x = 0

/-- Linear range of the restriction homomorphism. -/
abbrev imageOf (r : S →ₐ[ℂ] C) := LinearMap.range r.toLinearMap

/-- Multiplication on the range by the specified power of the open factor. -/
@[expose] def scaleOn (r : S →ₐ[ℂ] C) (g : S) (n : ℕ) :
    imageOf r →ₗ[ℂ] imageOf r where
  toFun a := ⟨r g ^ n * a.val,by
    obtain ⟨x,h⟩ := a.property
    change r x = a.val at h
    refine ⟨g ^ n * x,?_⟩
    change r (g ^ n * x) = _
    rw [map_mul,map_pow,h]⟩
  map_add' a b := Subtype.ext (mul_add _ _ _)
  map_smul' c a := by
    apply Subtype.ext
    change r g ^ n * (c • a.val) = c • (r g ^ n * a.val)
    rw [Algebra.smul_def,Algebra.smul_def,mul_left_comm]

variable {r : S →ₐ[ℂ] C} {g : S}

theorem Principal.cancel (h : Principal r g) (n : ℕ) (x y : C)
    (eqn : r g ^ n * x = r g ^ n * y) : x = y := by
  obtain ⟨d,hd⟩ := h.unit
  have e := congrArg (fun u : C => d ^ n * u) eqn
  simpa only [← mul_assoc,← mul_pow,hd,one_pow,one_mul] using e

/-- Linear restriction map with codomain narrowed to its range. -/
@[expose] def push (r : S →ₐ[ℂ] C) : S →ₗ[ℂ] imageOf r where
  toFun x := ⟨r x,x,rfl⟩
  map_add' x y := Subtype.ext (map_add r x y)
  map_smul' c x := Subtype.ext (map_smul r c x)

theorem Principal.onto [Module.Finite ℂ S] (h : Principal r g) :
    Function.Surjective r := by
  let : Module.Finite ℂ (imageOf r) :=
    Module.Finite.of_surjective (push r) (by
      rintro ⟨y,x,hx⟩
      exact ⟨x,Subtype.ext hx⟩)
  intro y
  obtain ⟨x,n,hx⟩ := h.denominator y
  have inj : Function.Injective (scaleOn r g n) := by
    intro a b eqn
    exact Subtype.ext (h.cancel n a.val b.val (congrArg Subtype.val eqn))
  have sur : Function.Surjective (scaleOn r g n) :=
    LinearMap.injective_iff_surjective.mp inj
  obtain ⟨a,ha⟩ := sur ⟨r x,x,rfl⟩
  obtain ⟨z,hz⟩ := a.property
  change r z = a.val at hz
  refine ⟨z,h.cancel n _ _ ?_⟩
  rw [hz,← hx]
  exact congrArg Subtype.val ha

end Cyc22.LengthInterface.Erasure
end
