module

public import RFT21DeletionSlotsInterface
public import RFT21DeletionLineInterface
public import RFT21DeletionQuotientInterface

public section

/- One literal inverse slot instead of an implicit change of base.
   False indexes s, true indexes b. The ideal is (b P(s) - 1). -/
noncomputable section
namespace Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Physical.Displayed.Endpoint
namespace Deletion.Parameter
open scoped BigOperators Classical

variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable (o e : ι) (w : ι → ℂ)
variable {A B : Type*} [CommRing A] [CommRing B] [Algebra ℂ A] [Algebra ℂ B]

/-- Product of required subset sums along the interpolating segment. -/
@[expose] def product (s : A) := doors o e (segment o e w s)

theorem natural (f : A →ₐ[ℂ] B) (s : A) :
    f (product o e w s) = product o e w (f s) := by
  simp only [product,doors,segment,map_prod,map_sum,map_add,map_sub,map_one,map_mul,f.commutes]

/-- Polynomial ring in the interpolation parameter and one inverse variable. -/
abbrev Two := MvPolynomial Bool ℂ

/-- Equation inverting the product along the segment. -/
@[expose] def row : Two :=
  MvPolynomial.X true * product o e w (MvPolynomial.X false : Two) - 1

/-- Principal ideal of the inverse equation. -/
abbrev pairIdeal : Ideal Two := Ideal.span {row o e w}

/-- Coordinate algebra of the segment where the required sums are invertible. -/
abbrev Base := Two ⧸ pairIdeal o e w

/-- Class of the interpolation variable. -/
@[expose] def S : Base o e w := Readback.slot (pairIdeal o e w) false
/-- Class of the inverse of the subset product. -/
@[expose] def Bslot : Base o e w := Readback.slot (pairIdeal o e w) true

theorem denominator : Bslot o e w * product o e w (S o e w) = 1 := by
  let q : Two →ₐ[ℂ] Base o e w := Ideal.Quotient.mkₐ ℂ (pairIdeal o e w)
  have h : q (row o e w) = 0 := by
    change Ideal.Quotient.mk (pairIdeal o e w) (row o e w) = 0
    have hit : row o e w ∈ ({row o e w} : Set Two) := rfl
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span hit)
  rw [row,map_sub,map_mul,natural,map_one,sub_eq_zero] at h
  exact h

/-- Evaluation at a parameter and a specified inverse of its product. -/
@[expose] def substitute (s b : A) (h : b * product o e w s = 1) : Base o e w →ₐ[ℂ] A := by
  let z : Bool → A := fun i => if i = true then b else s
  let f : Two →ₐ[ℂ] A := MvPolynomial.aeval z
  have killed : f (row o e w) = 0 := by
    rw [row,map_sub,map_mul,natural,map_one,sub_eq_zero]
    unfold f
    rw [MvPolynomial.aeval_X,MvPolynomial.aeval_X]
    exact h
  have kill : pairIdeal o e w ≤ RingHom.ker f.toRingHom := by
    apply Ideal.span_le.mpr
    intro p hp
    have heq : p = row o e w := hp
    rw [heq]
    exact killed
  exact Ideal.Quotient.liftₐ (R₁:=ℂ) (pairIdeal o e w) f (fun _ hp => kill hp)

theorem sub_slot (s b : A) (h : b * product o e w s = 1) (i : Bool) :
    substitute o e w s b h (Readback.slot (pairIdeal o e w) i) =
      if i = true then b else s := by
  change MvPolynomial.aeval (fun j : Bool => if j = true then b else s)
    (MvPolynomial.X i : Two) = _
  rw [MvPolynomial.aeval_X]

theorem finite {V : Submodule ℂ (ι → ℂ)}
    (ne : e ≠ o) (col : spike e ∉ V) (nonloop : ∃ v : V, v.val e ≠ 0) :
    Module.Finite (Base o e w) (Coords V o (segment o e w (S o e w))) :=
  coords_finite (stage_of_product (u:=segment o e w (S o e w)) ne col nonloop
    ⟨Bslot o e w,denominator o e w⟩)

end Deletion.Parameter
end Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Physical.Displayed.Endpoint
end
