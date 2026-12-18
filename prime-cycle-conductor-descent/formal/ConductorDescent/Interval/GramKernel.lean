module

public import ConductorDescent.Boundary.Overlaps
public import ConductorDescent.Interval.GramForm
public import ConductorDescent.Interval.FibreCuts

/-!
# The bilinear form of two right-overlap arrays

The column indexed by i is the indicator translated by its group
element. Taking its product with column j gives the overlap at
the right lag from i to j.
-/

public section

namespace ConductorDescent.Interval.Gram

universe u

open Finset
open scoped Classical

universe v

variable {I : Type u} {G : Type v} [Group G]

variable [Fintype G]

omit [Group G] in
theorem flag_mass (S : Finset G) : ∑ x, Boundary.Projection.mark S x = S.card := by
  simp [Boundary.Projection.mark]

private theorem flag_product (S : Finset G) (t : G) :
    (cuts S S t : ℤ) =
      ∑ x, (Boundary.Projection.mark S x : ℤ) * Boundary.Projection.mark S (x * t) := by
  rw [cuts_from, Nat.cast_sum]
  have ext : S = univ.filter (fun x => x ∈ S) := by ext; simp
  conv_lhs => enter [1]; rw [ext]
  rw [sum_filter]
  apply sum_congr rfl
  intro x _
  by_cases h : x ∈ S <;> simp [Boundary.Projection.mark, h]

theorem column_dot (S : Finset G) (a b : G) :
    (cuts S S (a⁻¹ * b) : ℤ) =
      ∑ x, (Boundary.Projection.mark S (x * a) : ℤ) * Boundary.Projection.mark S (x * b) := by
  rw [flag_product]
  symm
  have h := Equiv.sum_comp (Equiv.mulRight a)
    (fun x => (Boundary.Projection.mark S x : ℤ) * Boundary.Projection.mark S (x * (a⁻¹ * b)))
  simpa [mul_assoc] using h

variable [Fintype I]

omit [Fintype G] in
section

/-- Restrict a form invariant under simultaneous left translation to a family of columns. -/
@[expose]
def form (κ : I → G) (f : G → ℤ) : V I →ₗ[ℤ] V I →ₗ[ℤ] ℤ :=
  LinearMap.mk₂ ℤ (fun x y => ∑ i, ∑ j, x i * y j * f ((κ i)⁻¹ * κ j))
    (by intros; simp only [Pi.add_apply, add_mul, sum_add_distrib])
    (by intros; simp only [Pi.smul_apply, smul_eq_mul, mul_sum, mul_assoc])
    (by intros; simp only [Pi.add_apply, mul_add, add_mul, sum_add_distrib])
    (by
      intro c x y
      simp only [Pi.smul_apply, smul_eq_mul, mul_sum]
      apply sum_congr rfl
      intro i _
      apply sum_congr rfl
      intro j _
      ac_rfl)

theorem form_apply (κ : I → G) (f : G → ℤ) (x y : V I) :
    form κ f x y = ∑ i, ∑ j, x i * y j * f ((κ i)⁻¹ * κ j) := rfl

theorem form_atom (κ : I → G) (f : G → ℤ) (i j : I) :
    form κ f (atom i) (atom j) = f ((κ i)⁻¹ * κ j) := by
  simp [form_apply, atom, mul_ite, ite_mul]

theorem form_symmetric (κ : I → G) {f : G → ℤ} (sym : ∀ t, f t⁻¹ = f t) (x y : V I) :
    form κ f x y = form κ f y x := by
  rw [form_apply, form_apply, sum_comm]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  rw [mul_comm (x j), ← sym ((κ j)⁻¹ * κ i), mul_inv_rev, inv_inv]

/-- A linear combination of the translated columns. -/
@[expose]
noncomputable def combination (κ : I → G) (S : Finset G) (x : V I) (a : G) : ℤ :=
  ∑ i, x i * Boundary.Projection.mark S (a * κ i)

end

theorem column_sum (κ : I → G) (S : Finset G) (x : V I) :
    ∑ a, combination κ S x a = (∑ i, x i) * S.card := by
  rw [sum_mul]
  unfold combination
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [← mul_sum, ← Nat.cast_sum]
  exact congrArg (fun t : ℕ => x i * (t : ℤ))
    ((Equiv.sum_comp (Equiv.mulRight (κ i)) (Boundary.Projection.mark S)).trans (flag_mass S))

end ConductorDescent.Interval.Gram
