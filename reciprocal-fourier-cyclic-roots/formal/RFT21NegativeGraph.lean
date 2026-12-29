module

public import RFT21NegativeMarks

public section

/- The given BoundaryFibre.scheme, not a new set of solutions. -/
noncomputable section
namespace Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Physical.Displayed.Endpoint
open BoundaryFibre
open scoped Classical

variable (G : Type) [AddCommGroup G] [Fintype G] [DecidableEq G] (r : ℝ)

/-- Normalized reciprocal algebra for the negative off-peak parameter. -/
abbrev Graph := scheme (forward G) (backward G) (negativePowers G r) 0

/-- Ideal of the normalized negative off-peak equations. -/
abbrev graphIdeal : Ideal (MvPolynomial (G ⊕ G) ℂ) :=
  Ideal.span (Set.range (equations (forward G) (backward G) (negativePowers G r) 0))

/-- Projection from polynomials in both sets of variables to the graph algebra. -/
abbrev graphMap : MvPolynomial (G ⊕ G) ℂ →ₐ[ℂ] Graph G r :=
  Ideal.Quotient.mkₐ ℂ (graphIdeal G r)

/-- Class of the original coordinate at a group element. -/
@[expose] def source (g : G) : Graph G r := graphMap G r (MvPolynomial.X (.inl g))
/-- Class of the reciprocal variable at a group element in the graph algebra. -/
@[expose] def reciprocal (g : G) : Graph G r := graphMap G r (MvPolynomial.X (.inr g))

omit [DecidableEq G] in
theorem killed (k : Option (Label G)) :
    graphMap G r (equations (forward G) (backward G) (negativePowers G r) 0 k) = 0 := by
  change Ideal.Quotient.mk (graphIdeal G r)
    (equations (forward G) (backward G) (negativePowers G r) 0 k) = 0
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨k,rfl⟩)

omit [DecidableEq G] in
theorem anchor : source G r 0 = 1 := by
  have h := killed G r none
  rw [equations] at h
  rw [map_sub,map_one,sub_eq_zero] at h
  exact h

omit [DecidableEq G] in
theorem inverse_row (g : G) : source G r g * reciprocal G r g = 1 := by
  have h := killed G r (some (.inl g))
  rw [equations] at h
  rw [map_sub,map_mul,map_one,sub_eq_zero] at h
  exact h

omit [DecidableEq G] in
theorem spectrum_row (χ : AddChar G ℂ) :
    mode G (forward G) (source G r) χ * mode G (backward G) (reciprocal G r) χ =
      algebraMap ℂ (Graph G r) (negativePowers G r χ) := by
  have h := killed G r (some (.inr χ))
  rw [equations] at h
  have c (a : ℂ) : graphMap G r (MvPolynomial.C a) =
      algebraMap ℂ (Graph G r) a := (graphMap G r).commutes a
  simp only [map_sub,map_mul,map_sum,c,sub_eq_zero] at h
  exact h

omit [DecidableEq G] in
theorem marked_row (l : Label G) :
    forms G (source G r) l * against G (reciprocal G r) l =
      algebraMap ℂ (Graph G r) (charges G r l) := by
  cases l with
  | inl i =>
    change source G r i * (algebraMap ℂ (Graph G r) (-(Fintype.card G : ℂ)) *
      reciprocal G r i) = algebraMap ℂ (Graph G r) (-(Fintype.card G : ℂ))
    rw [mul_left_comm,inverse_row,mul_one]
  | inr χ => exact spectrum_row G r χ

end Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Physical.Displayed.Endpoint
