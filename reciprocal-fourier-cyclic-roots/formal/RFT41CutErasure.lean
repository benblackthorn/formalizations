module

public import RFT41CutExt
public import RFT41CutModel

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.ProductPencil

open Module Decone Loss Compactness Fibre LocalChart

variable {I E : Type*} [Fintype I] [DecidableEq I] [NormedAddCommGroup E]
  [NormedSpace ℂ E] [FiniteDimensional ℂ E] {L : I → Module.Dual ℂ E}
  (P : Patch L) (d : I)
  {A : Type*} [CommRing A] [Algebra ℂ A]

variable (hj : P.j ≠ d)

/-- Normalized solution of the deleted arrangement obtained from a zero of the erasure rows. -/
noncomputable abbrev eraseNormal (p : Point (eraseRows P d) A) :
    Normal (old L d) (L P.j) (oldW P d hj) A where
  z := location P p.val
  h := oldInv P d p.val
  gauge := P.at_gauge _
  reciprocal := mark_old P d p
  critical := by
    have h := mark_zero P d hj p (by rw [on_erasure P d p, mul_zero])
    apply LinearMap.ext
    intro v
    have h' := DFunLike.congr_fun h v
    rw [adjusted_apply, on_erasure P d p, smul_zero, add_zero] at h'
    exact h'

/-- Extend a normalized deletion solution by the zero inverse coordinate. -/
noncomputable abbrev erasePoint (p : Normal (old L d) (L P.j) (oldW P d hj) A) :
    Point (eraseRows P d) A := by
  refine ⟨pack P d p.z p.h 0, assemble P d hj (MvPolynomial.X (.inr d))
    p.z p.h 0 p.gauge p.reciprocal ?_ ?_⟩
  · apply LinearMap.ext
    intro v
    rw [adjusted_apply, smul_zero, add_zero]
    exact DFunLike.congr_fun p.critical v
  · rw [MvPolynomial.aeval_X]
    exact pack_y P d p.z p.h 0

/-- Forget the marked slot; insert zero in the inverse direction.
Every old reciprocal, including the original gauge, is preserved. -/
noncomputable abbrev erasure : View (eraseRows P d) (lower P d hj) (oldW P d hj) where
  observe S _ _ :=
    { toFun := eraseNormal P d hj
      invFun := erasePoint P d hj
      left_inv p := by
        apply cut_ext P d
        · exact pack_z P d (location P p.val) (oldInv P d p.val) 0 (P.at_gauge _)
        · exact (pack_y P d (location P p.val) (oldInv P d p.val) 0).trans
            (on_erasure P d p).symm
      right_inv p := normal_unique _ _ (pack_z P d p.z p.h 0 p.gauge) }
  natural := by
    intro A B _ _ _ _ g p
    apply normal_unique
    apply LinearMap.ext
    intro r
    exact (location_change P d p g r).symm

/-- Identify the erasure quotient with the coordinate algebra of the deleted patch. -/
noncomputable abbrev deletion :
    CoordRing (eraseRows P d) ≃ₐ[ℂ] (lower P d hj).Scheme (oldW P d hj) :=
  (erasure P d hj).quotient (direction_total (lower P d hj).j)

end Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.ProductPencil
