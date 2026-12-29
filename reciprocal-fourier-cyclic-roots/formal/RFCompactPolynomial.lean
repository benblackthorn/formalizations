module

public import RFCompactBounded
public import Mathlib.RingTheory.Ideal.Quotient.Operations

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Compactness

open MvPolynomial

variable {ι : Type*} (F : ι → MvPolynomial ι ℂ)

/-- Simultaneous complex solutions of the given polynomial equations. -/
abbrev solutions : Set (ι → ℂ) := {z | ∀ i, eval z (F i) = 0}

/-- Ideal spanned by the given polynomial relations. -/
noncomputable abbrev relations := Ideal.span (Set.range F)

/-- Complex coordinate ring of the polynomial system. -/
abbrev CoordRing := MvPolynomial ι ℂ ⧸ relations F

/-- Projection to the coordinate ring of the polynomial system. -/
noncomputable abbrev cls := Ideal.Quotient.mkₐ ℂ (relations F)

theorem cls_zero (i : ι) : cls F (F i) = 0 :=
  Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_range_self i))

theorem kills (q : solutions F) : relations F ≤ RingHom.ker (eval q.val) := by
  apply Ideal.span_le.mpr
  rintro _ ⟨i, rfl⟩
  exact RingHom.mem_ker.mpr (q.property i)

/-- Evaluation homomorphism at a solution of the polynomial system. -/
@[expose] noncomputable def atSolution (q : solutions F) : CoordRing F →ₐ[ℂ] ℂ :=
  Ideal.Quotient.liftₐ _ (aeval q.val) fun _ h => RingHom.mem_ker.mp (kills F q h)

theorem atSolution_cls (q : solutions F) (p : MvPolynomial ι ℂ) :
    atSolution F q (cls F p) = eval q.val p := rfl

theorem atSolution_X (q : solutions F) (i : ι) :
    atSolution F q (cls F (X i)) = q.val i :=
  (atSolution_cls F q _).trans (eval_X i)

/-- Coordinate read from the image of its variable under an algebra map. -/
noncomputable abbrev position (φ : CoordRing F →ₐ[ℂ] ℂ) (i : ι) :=
  φ (cls F (X i))

theorem read_position (φ : CoordRing F →ₐ[ℂ] ℂ) (p : MvPolynomial ι ℂ) :
    φ (cls F p) = eval (position F φ) p :=
  DFunLike.congr_fun (aeval_unique (φ.comp (cls F))) p

theorem position_solution (φ : CoordRing F →ₐ[ℂ] ℂ) : position F φ ∈ solutions F := by
  intro i
  rw [← read_position, cls_zero, map_zero]

end Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Compactness
