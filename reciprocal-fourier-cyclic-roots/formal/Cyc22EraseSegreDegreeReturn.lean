module

public import Cyc22EraseSegreDegreeEmit

public section

/- Positive unnormalized Fourier rows and all 44 labelled cuts.
   The balanced sign is the simultaneous negative of the chart weight. -/
noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt
namespace Plane.Interior.Spread.Compare
open Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Physical.Displayed.Endpoint
open Cyc22.LengthInterface
open Cyc22.LengthInterface.Nonresonant
open scoped BigOperators Classical

variable {R : Type} [CommRing R] [Algebra ℂ R]
variable {q a t : ℂ}

/-- Reciprocal time and frequency variables combined on the two sets of marks. -/
abbrev invPair (q t : ℂ) : Mark → Target q t := Sum.elim (Y q t) (T q t)
/-- Reciprocal coordinates obtained by unscaling the second atlas generators. -/
abbrev invBook (q t : ℂ) := unscale (weights t) (D q t)

theorem book_lift (q t : ℂ) :
    ∃ f : Book q t →ₐ[ℂ] Target q t,
      (∀ i, f (U q t i) = forms q (X q t) i) ∧
      ∀ i, f (D q t i) = scale (weights t) (invPair q t) i :=
  emit (q := q) (t := t) (graph_of_weighted (balance t) (graph_rows (actual q t)))

theorem chart_lift (q : ℂ) (live : ev t barrier ≠ 0) :
    ∃ p : Target q t →ₐ[ℂ] Book q t,
      (∀ i, p (X q t i) = Nonresonant.readTime (U q t) i) ∧
      ∀ s, p (invPair q t s) = invBook q t s := by
  have hw := weighted_of_graph (generic_nonzero (admitted live)) (book_rows q t)
  obtain ⟨p,hx,hy,ht⟩ := realize (q := q) (t := t) (chart_rows hw)
  refine ⟨p,hx,?_⟩
  rintro (i | j)
  · exact hy i
  · exact ht j

theorem return_book (live : ev t barrier ≠ 0)
    (f : Book q t →ₐ[ℂ] Target q t) (p : Target q t →ₐ[ℂ] Book q t)
    (hu : ∀ i, f (U q t i) = forms q (X q t) i)
    (hd : ∀ i, f (D q t i) = scale (weights t) (invPair q t) i)
    (hx : ∀ i, p (X q t i) = Nonresonant.readTime (U q t) i)
    (hz : ∀ i, p (invPair q t i) = invBook q t i) (x : Book q t) :
    p (f x) = x := by
  obtain ⟨u,d⟩ := graph_return (generic_nonzero (admitted live)) (book_rows q t)
  refine book_fixed (q := q) (t := t) (p.comp f) ?_ ?_ x
  · intro i
    change p (f (U q t i)) = _
    rw [hu]
    refine Eq.trans ?_ (congrFun u i)
    rcases i with i | j
    · exact hx i
    · change p (∑ i : G, Cyc22.LengthInterface.coeff q j i • X q t i) =
        ∑ i : G, Cyc22.LengthInterface.coeff q j i • Nonresonant.readTime (U q t) i
      rw [map_sum]
      refine Finset.sum_congr rfl ?_
      intro i _
      rw [← hx i]
      exact p.toLinearMap.map_smul _ _
  · intro i
    change p (f (D q t i)) = _
    rw [hd]
    refine Eq.trans ?_ (congrFun d i)
    change p (weights t i • invPair q t i) = weights t i • invBook q t i
    rw [← hz i]
    exact p.toLinearMap.map_smul _ _

end Plane.Interior.Spread.Compare
end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt
end
