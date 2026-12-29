module

public import Cyc22EraseSegreDegreeRows

public section

/- Positive unnormalized Fourier rows and all 44 labelled cuts.
   The balanced sign is the simultaneous negative of the chart weight. -/
noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt
namespace Plane.Interior.Spread.Compare
open Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Physical.Displayed.Endpoint
open Cyc22.LengthInterface.Nonresonant
open scoped BigOperators Classical

variable {R : Type} [CommRing R] [Algebra ℂ R]
variable {q a t : ℂ}

/-- Arrangement atlas at the time and frequency pencil weights. -/
abbrev Book (q t : ℂ) := atlas q (weights t)
/-- Ideal of the deletion presentation at the pencil weights. -/
abbrev ledger (q t : ℂ) := Deletion.relations (V q) origin (weights t)
/-- Quotient map for the weighted deletion presentation. -/
abbrev bookMap (q t : ℂ) : Deletion.Raw Mark ℂ →ₐ[ℂ] Book q t :=
  Ideal.Quotient.mkₐ ℂ (ledger q t)
/-- First family of generator classes in the weighted atlas. -/
abbrev U (q t : ℂ) (i : Mark) := bookMap q t (MvPolynomial.X (.inl i))
/-- Second family of generator classes in the weighted atlas. -/
abbrev D (q t : ℂ) (i : Mark) := bookMap q t (MvPolynomial.X (.inr i))

theorem book_rows (q t : ℂ) :
    Deletion.Graph (V q) origin (weights t) (U q t) (D q t) := by
  refine Deletion.graph_of_map (bookMap q t) ?_
  intro i
  change Ideal.Quotient.mk (ledger q t) (Deletion.equation (V q) origin (weights t) i) = 0
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨i,rfl⟩)

theorem book_fixed (u : Book q t →ₐ[ℂ] Book q t)
    (hx : ∀ i, u (U q t i) = U q t i)
    (hd : ∀ i, u (D q t i) = D q t i) (z : Book q t) : u z = z := by
  have letters (l : Mark ⊕ Mark) :
      u (bookMap q t (MvPolynomial.X l)) = bookMap q t (MvPolynomial.X l) := by
    rcases l with i | i
    · exact hx i
    · exact hd i
  obtain ⟨P,hP⟩ := Ideal.Quotient.mkₐ_surjective (R₁ := ℂ) (ledger q t) z
  change bookMap q t P = z at hP
  rw [← hP]
  clear hP z
  induction P using MvPolynomial.induction_on with
  | C b =>
    change u (bookMap q t (algebraMap ℂ (Deletion.Raw Mark ℂ) b)) =
      bookMap q t (algebraMap ℂ _ b)
    rw [(bookMap q t).commutes,u.commutes]
  | add P Q hP hQ => rw [map_add,map_add,hP,hQ]
  | mul_X P i hP => rw [map_mul,map_mul,hP,letters]

end Plane.Interior.Spread.Compare
end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt
end
