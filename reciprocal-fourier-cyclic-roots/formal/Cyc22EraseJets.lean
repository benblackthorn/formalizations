module

public import Cyc22EraseCotangent

public section

/- Work on the full quotient by m², not the reduced quotient by m.
   Projection onto increments has a first-order product rule. -/
noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving
open scoped BigOperators Classical
open scoped Classical Pointwise

variable {R S : Type} [CommRing R] [Algebra ℂ R] [CommRing S] [Algebra ℂ S]

/-- Square of the ideal of functions vanishing at the marked point. -/
abbrev square (p : S →ₐ[ℂ] ℂ) : Ideal S := vanishing p • vanishing p
/-- First-order neighborhood obtained by quotienting by the squared point ideal. -/
abbrev First (p : S →ₐ[ℂ] ℂ) := S ⧸ square p
/-- Projection to the first-order neighborhood of the point. -/
abbrev reduceAt (p : S →ₐ[ℂ] ℂ) : S →ₐ[ℂ] First p :=
  Ideal.Quotient.mkₐ ℂ (square p)

/-- Linear subtraction of the scalar value at a marked point. -/
@[expose] def increment (p : S →ₐ[ℂ] ℂ) : S →ₗ[ℂ] S where
  toFun x := x - algebraMap ℂ S (p x)
  map_add' x y := by
    rw [map_add,map_add]
    ring
  map_smul' c x := by
    change c • x - algebraMap ℂ S (p (c • x)) = c • (x - algebraMap ℂ S (p x))
    rw [smul_sub,map_smul,smul_eq_mul,map_mul]
    simp only [Algebra.smul_def]

theorem increment_at (p : S →ₐ[ℂ] ℂ) (x : S) :
    increment p x = x - algebraMap ℂ S (p x) := rfl

theorem increment_mem (p : S →ₐ[ℂ] ℂ) (x : S) :
    increment p x ∈ vanishing p := by
  change p (x - algebraMap ℂ S (p x)) = 0
  rw [map_sub,p.commutes]
  exact sub_self _

/-- Increment of an element modulo the square of the point ideal. -/
@[expose] def jet (p : S →ₐ[ℂ] ℂ) : S →ₗ[ℂ] First p :=
  (reduceAt p).toLinearMap.comp (increment p)

theorem jet_at (p : S →ₐ[ℂ] ℂ) (x : S) :
    jet p x = reduceAt p (increment p x) := rfl

theorem reduce_zero (p : S →ₐ[ℂ] ℂ) (x : S) :
    reduceAt p x = 0 ↔ x ∈ square p := by
  change Ideal.Quotient.mk (square p) x = 0 ↔ _
  exact Ideal.Quotient.eq_zero_iff_mem

theorem product_jet (p : S →ₐ[ℂ] ℂ) (x y : S) :
    jet p (x*y) = p x • jet p y + p y • jet p x := by
  have e : increment p (x*y) =
      p x • increment p y + p y • increment p x + increment p x * increment p y := by
    simp only [increment_at,Algebra.smul_def,map_mul]
    ring
  have z : reduceAt p (increment p x * increment p y) = 0 :=
    (reduce_zero p _).mpr (Submodule.smul_mem_smul (increment_mem p x) (increment_mem p y))
  simp only [jet_at,e,map_add,map_smul,z,add_zero]

/-- Linear functional applied to the first-order increment. -/
@[expose] def test (p : S →ₐ[ℂ] ℂ) (l : First p →ₗ[ℂ] ℂ) : S →ₗ[ℂ] ℂ :=
  l.comp (jet p)

theorem test_mul (p : S →ₐ[ℂ] ℂ) (l : First p →ₗ[ℂ] ℂ) (x y : S) :
    test p l (x*y) = p x * test p l y + p y * test p l x := by
  simp only [test,LinearMap.comp_apply,product_jet,map_add,map_smul,smul_eq_mul]

end Cyc22.LengthInterface.Erasure.Moving
end
