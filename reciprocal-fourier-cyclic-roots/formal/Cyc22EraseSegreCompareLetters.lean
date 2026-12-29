module

import Cyc22ProductEvaluate
public import Cyc22EraseSegreFlatConstancy
public import Cyc22EraseSegrePencilRead

public section

/- Original labelled saturated section versus one weighted fibre.
   H stores the negative product; the two inverse families are distinct. -/
noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt
namespace Plane.Interior.Spread.Compare
open scoped BigOperators Classical

variable {R : Type} [CommRing R] [Algebra ℂ R]
variable {q a t : ℂ}

/-- Critical coordinate ring at the pencil parameter. -/
abbrev Target (q t : ℂ) := Critical q (pencil t)
/-- Ideal of the chart relations at the specified pencil weights. -/
abbrev written (q t : ℂ) := Ideal.span (Set.range (chartRel q (pencil t)))
/-- Quotient homomorphism onto the pencil critical ring. -/
abbrev decode (q t : ℂ) : ChartPoly ℂ →ₐ[ℂ] Target q t :=
  Ideal.Quotient.mkₐ ℂ (written q t)
/-- Class of the time coordinate at the pencil parameter. -/
abbrev X (q t : ℂ) (i : G) := decode q t (x i)
/-- Class of the reciprocal time coordinate at the pencil parameter. -/
abbrev Y (q t : ℂ) (i : G) := decode q t (dx i)
/-- Class of the reciprocal frequency coordinate at the pencil parameter. -/
abbrev T (q t : ℂ) (j : G) := decode q t (ty j)

theorem actual (q t : ℂ) :
    PencilRows q (algebraMap ℂ (Target q t) t) (X q t) (Y q t) (T q t) := by
  refine pencil_rows (K := ℂ) (R := Target q t) (fun _ => rfl) (decode q t) q t ?_
  intro i
  change Ideal.Quotient.mk (written q t) (chartRel q (pencil t) i) = 0
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨i,rfl⟩)

/-- Segre family from the physical chart rows at the chosen parameter. -/
abbrev tensor (q t : ℂ) : SegreFamily q (Target q t) := (actual q t).family

theorem derivative_at (e : ChartPoly ℂ →ₐ[ℂ] R) (q t : ℂ) (i : Off) :
    e (chartRel q (pencil t) (.inr (.inr (.inr i)))) =
      dual q (fun j => e (ty j)) i.val - (1+algebraMap ℂ R t) * e (dx i.val) :=
  pencil_derivative (K := ℂ) (R := R) (fun _ => rfl) e q t i

theorem realize {U V W : G → R}
    (rows : PencilRows q (algebraMap ℂ R t) U V W) :
    ∃ p : Target q t →ₐ[ℂ] R, (∀ i, p (X q t i) = U i) ∧
      (∀ j, p (Y q t j) = V j) ∧ ∀ j, p (T q t j) = W j := by
  let z : LengthInterface.Slot → R := Sum.elim U (Sum.elim V W)
  let e : ChartPoly ℂ →ₐ[ℂ] R := MvPolynomial.aeval z
  have hx (i : G) : e (x i) = U i := by
    change MvPolynomial.aeval z (MvPolynomial.X (.inl i)) = _
    rw [MvPolynomial.aeval_X]; rfl
  have hy (i : G) : e (dx i) = V i := by
    change MvPolynomial.aeval z (MvPolynomial.X (.inr (.inl i))) = _
    rw [MvPolynomial.aeval_X]; rfl
  have ht (j : G) : e (ty j) = W j := by
    change MvPolynomial.aeval z (MvPolynomial.X (.inr (.inr j))) = _
    rw [MvPolynomial.aeval_X]; rfl
  have rel : written q t ≤ RingHom.ker e.toRingHom := by
    apply Ideal.span_le.mpr
    rintro _ ⟨i,rfl⟩
    change e (chartRel q (pencil t) i) = 0
    rcases i with b | i | j | l
    · rw [chartRel,map_sub,hx,rows.gauge,map_one,sub_self]
    · rw [chartRel,map_sub,map_mul,hx,hy,rows.time,map_one,sub_self]
    · rw [chartRel,map_sub,map_mul,fourier_image,show (fun i => e (x i)) = U from funext hx,
        ht,rows.freq,map_one,sub_self]
    · rw [derivative_at,hy,show (fun i => e (ty i)) = W from funext ht,
        rows.diff l,sub_self]
  exact ⟨Ideal.Quotient.liftₐ (R₁ := ℂ) (written q t) e (fun _ h => rel h),hx,hy,ht⟩

end Plane.Interior.Spread.Compare
end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt
end
