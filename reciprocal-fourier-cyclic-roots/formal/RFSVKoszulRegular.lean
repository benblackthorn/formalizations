module

public import RFSVKoszulExact
import Mathlib.LinearAlgebra.ExteriorAlgebra.Basis

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.MarkedFiniteModel.Koszul

variable {R ι : Type*} [CommRing R] [Fintype ι]

/-- Transpose a regular ladder modulo the parameter into parameter regularity
modulo the equations. This applies to nonreduced isolated special fibres. -/
theorem range_cancel (f : (ι → R) →ₗ[R] R) {t : R}
    (P : Ladder (LinearMap.range f) t (Fintype.card ι))
    (ht : ∀ a : R, t * a = 0 → a = 0) {x : R} (hx : t * x ∈ LinearMap.range f) :
    x ∈ LinearMap.range f := by
  classical
  let b := ((Pi.basisFun R ι).reindex (Fintype.equivFin ι)).ExteriorAlgebra
  obtain ⟨c, hc⟩ := hx
  have hz : Invisible (P.I 0) (delta f (ExteriorAlgebra.ι R c)) := by
    rw [P.start, delta_generator, hc, map_mul, ← Algebra.smul_def]
    exact Invisible.scalar (Ideal.subset_span (by rfl)) _
  let v : Fin 1 → ι → R := fun _ => c
  have hv : ExteriorAlgebra.ιMulti R 1 v = ExteriorAlgebra.ι R c := by
    simpa only [v, ExteriorAlgebra.ιMulti_zero_apply, mul_one] using
      ExteriorAlgebra.ιMulti_succ_apply (R := R) (n := 0) v
  have hw := word_exact b f P (Fintype.card ι) 0 (Nat.zero_add _) v (by rwa [hv])
  rw [P.start, hv] at hw
  have hread : (aug R (ι → R)).toLinearMap (delta f (ExteriorAlgebra.ι R c)) = t * x := by
    change aug R (ι → R) (delta f (ExteriorAlgebra.ι R c)) = t * x
    rw [delta_generator, aug_scalar, hc]
  obtain ⟨y, hy⟩ :=
    descend_scalar b (delta f) (delta_sq f) (aug R (ι → R)).toLinearMap ht hread hw
  rw [← hy]
  exact aug_delta_mem f y

theorem equation_cancel (G : ι → R) {t : R}
    (P : Ladder (Ideal.span (Set.range G)) t (Fintype.card ι))
    (ht : ∀ a : R, t * a = 0 → a = 0) {x : R} (hx : t * x ∈ Ideal.span (Set.range G)) :
    x ∈ Ideal.span (Set.range G) := by
  have hJ : LinearMap.range (Fintype.linearCombination R G) = Ideal.span (Set.range G) :=
    Fintype.range_linearCombination R G
  rw [← hJ] at P hx ⊢
  exact range_cancel _ P ht hx

theorem quotient_regular (G : ι → R) {t : R}
    (P : Ladder (Ideal.span (Set.range G)) t (Fintype.card ι))
    (ht : ∀ a : R, t * a = 0 → a = 0) :
    ∀ y : R ⧸ Ideal.span (Set.range G), Ideal.Quotient.mk _ t * y = 0 → y = 0 := by
  intro y
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
  rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem, Ideal.Quotient.eq_zero_iff_mem]
  exact fun h => equation_cancel G P ht h

end Legendre.Kary.Signed.Laurent.FourierNewton.MarkedFiniteModel.Koszul
