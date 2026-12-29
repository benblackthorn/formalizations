module

public import RFT21DeletionQuotientInterface
public import Mathlib.Algebra.MvPolynomial.Eval

public section

/- Labelled coordinates and the universal A-map into a receiving
   algebra. No restrictions on nilpotents of the target. -/
noncomputable section
namespace Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Physical.Displayed.Endpoint
namespace Deletion.Universal
open MvPolynomial
open scoped BigOperators Classical

variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {A : Type*} [CommRing A] [Algebra ℂ A]
variable (V : Submodule ℂ (ι → ℂ)) (o : ι) (u : ι → A)

/-- Projection from the raw polynomial ring to the universal graph algebra. -/
abbrev pi : Raw ι A →ₐ[A] Coords V o u := Ideal.Quotient.mkₐ A (relations V o u)

/-- Universal primal coordinate in the graph quotient. -/
@[expose] def x (i : ι) : Coords V o u := pi V o u (X (.inl i))
/-- Universal dual coordinate in the graph quotient. -/
@[expose] def d (i : ι) : Coords V o u := pi V o u (X (.inr i))

omit [DecidableEq ι] in
theorem rows :
    Graph V o u (x V o u) (d V o u) := by
  refine graph_of_map (pi V o u) ?_
  intro k
  change Ideal.Quotient.mk (relations V o u) (equation V o u k) = 0
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨k,rfl⟩)

variable {R : Type*} [CommRing R] [Algebra ℂ R] [Algebra A R] [IsScalarTower ℂ A R]
variable {V o u} {l r : ι → R}

omit [DecidableEq ι] in
theorem vanishes (h : Graph V o u l r) (k : Address V) :
    aeval (Sum.elim l r) (equation V o u k) = 0 := by
  have coeff (z : ℂ) : algebraMap A R (algebraMap ℂ A z) = algebraMap ℂ R z :=
    (IsScalarTower.algebraMap_apply ℂ A R z).symm
  cases k with
  | inl i =>
    cases i with
    | none =>
      simp only [equation,map_sub,aeval_X,map_one,sub_eq_zero]
      exact h.anchor
    | some i =>
      simp only [equation,map_sub,map_mul,aeval_X,aeval_C,sub_eq_zero]
      exact h.rows i
  | inr j =>
    cases j with
    | inl c =>
      simp only [equation,map_sum,map_mul,aeval_C,coeff,aeval_X]
      simpa only [Sum.elim_inl, Algebra.smul_def] using h.linear.left c.val c.property
    | inr v =>
      simp only [equation,map_sum,map_mul,aeval_C,coeff,aeval_X]
      simpa only [Sum.elim_inr, Algebra.smul_def] using h.linear.right v

/-- Evaluation of the universal algebra at coordinates satisfying the graph conditions. -/
@[expose] def lift (h : Graph V o u l r) : Coords V o u →ₐ[A] R := by
  let f : Raw ι A →ₐ[A] R := aeval (Sum.elim l r)
  have kill : relations V o u ≤ RingHom.ker f.toRingHom := by
    apply Ideal.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact vanishes h i
  exact Ideal.Quotient.liftₐ (R₁:=A) (relations V o u) f (fun _ hp => kill hp)

omit [DecidableEq ι] in
theorem lift_x (h : Graph V o u l r) (i : ι) : lift h (x V o u i) = l i := by
  change aeval (Sum.elim l r) (X (.inl i) : Raw ι A) = _
  rw [aeval_X]; rfl

omit [DecidableEq ι] in
theorem lift_d (h : Graph V o u l r) (i : ι) : lift h (d V o u i) = r i := by
  change aeval (Sum.elim l r) (X (.inr i) : Raw ι A) = _
  rw [aeval_X]; rfl

end Deletion.Universal
end Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Physical.Displayed.Endpoint
end
