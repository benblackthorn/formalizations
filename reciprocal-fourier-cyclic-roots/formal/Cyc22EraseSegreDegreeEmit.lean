module

public import Cyc22EraseSegreDegreeBook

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

theorem emit {u d : Mark → R}
    (h : Deletion.Graph (V q) origin (weights t) u d) :
    ∃ p : Book q t →ₐ[ℂ] R, (∀ i, p (U q t i) = u i) ∧ ∀ i, p (D q t i) = d i := by
  let e : Deletion.Raw Mark ℂ →ₐ[ℂ] R := MvPolynomial.aeval (Sum.elim u d)
  have hx (i : Mark) : e (MvPolynomial.X (.inl i)) = u i := by
    unfold e
    rw [MvPolynomial.aeval_X]; rfl
  have hd (i : Mark) : e (MvPolynomial.X (.inr i)) = d i := by
    unfold e
    rw [MvPolynomial.aeval_X]; rfl
  have ec (z : ℂ) : e (MvPolynomial.C z) = algebraMap ℂ R z := e.commutes z
  have kill : ledger q t ≤ RingHom.ker e.toRingHom := by
    apply Ideal.span_le.mpr
    rintro _ ⟨i,rfl⟩
    change e (Deletion.equation (V q) origin (weights t) i) = 0
    rcases i with o | c | v
    · cases o with
      | none => rw [Deletion.equation,map_sub,hx,h.anchor,map_one,sub_self]
      | some i => rw [Deletion.equation,map_sub,map_mul,hx,hd,ec,h.rows,sub_self]
    · rw [Deletion.equation,map_sum]
      refine Eq.trans ?_ (h.linear.left c.val c.property)
      apply Finset.sum_congr rfl
      intro j _
      rw [map_mul,ec,hx,Algebra.smul_def]; rfl
    · rw [Deletion.equation,map_sum]
      refine Eq.trans ?_ (h.linear.right v)
      apply Finset.sum_congr rfl
      intro j _
      rw [map_mul,ec,hd,Algebra.smul_def]; rfl
  exact ⟨Ideal.Quotient.liftₐ (R₁ := ℂ) (ledger q t) e (fun _ h => kill h),hx,hd⟩

end Plane.Interior.Spread.Compare
end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt
end
