module

public import Cyc22EraseSegreDegreeReturn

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

theorem return_target (live : ev t barrier ≠ 0)
    (f : Book q t →ₐ[ℂ] Target q t) (p : Target q t →ₐ[ℂ] Book q t)
    (hu : ∀ i, f (U q t i) = forms q (X q t) i)
    (hd : ∀ i, f (D q t i) = scale (weights t) (invPair q t) i)
    (hx : ∀ i, p (X q t i) = Nonresonant.readTime (U q t) i)
    (hz : ∀ i, p (invPair q t i) = invBook q t i) (x : Target q t) :
    f (p x) = x := by
  obtain ⟨u,d⟩ := weighted_return (generic_nonzero (admitted live)) q (X q t) (invPair q t)
  let e := f.comp p
  have ex (i : G) : e (X q t i) = X q t i := by
    change f (p (X q t i)) = _
    rw [hx,Nonresonant.readTime,hu]
    exact congrFun u i
  have ez (i : Mark) : e (invPair q t i) = invPair q t i := by
    change f (p (invPair q t i)) = _
    rw [hz]
    refine Eq.trans ?_ (congrFun d i)
    change f ((weights t i)⁻¹ • D q t i) =
      (weights t i)⁻¹ • scale (weights t) (invPair q t) i
    exact (f.toLinearMap.map_smul _ _).trans (congrArg ((weights t i)⁻¹ • ·) (hd i))
  have ey (i : G) : e (Y q t i) = Y q t i := ez (.inl i)
  have et (i : G) : e (T q t i) = T q t i := ez (.inr i)
  refine target_fixed (q := q) live e ?_ ?_ x
  · intro i j
    change e (X q t i * twist (algebraMap ℂ (Target q t) t) (Y q t) j) =
      X q t i * twist (algebraMap ℂ (Target q t) t) (Y q t) j
    simp only [twist,map_mul,map_add,map_one,e.commutes,ex,ey]
  · intro i j
    change e (-(X q t i * T q t j)) = -(X q t i * T q t j)
    rw [map_neg,map_mul,ex,et]

theorem graph_equivalence (q : ℂ) (live : ev t barrier ≠ 0) :
    Nonempty (atlas q (weights t) ≃ₐ[ℂ] Critical q (pencil t)) := by
  obtain ⟨f,hu,hd⟩ := book_lift q t
  obtain ⟨p,hx,hz⟩ := chart_lift q live
  have left := return_book (q := q) live f p hu hd hx hz
  have right := return_target (q := q) live f p hu hd hx hz
  refine ⟨AlgEquiv.ofBijective f ⟨?_,fun y => ⟨p y,right y⟩⟩⟩
  intro x y h
  exact (left x).symm.trans ((congrArg p h).trans (left y))

end Plane.Interior.Spread.Compare
end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt
end
