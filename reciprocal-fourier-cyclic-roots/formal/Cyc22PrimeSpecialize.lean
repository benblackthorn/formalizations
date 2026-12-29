module

public import Cyc22PrimeChannels
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.RingTheory.Polynomial.Cyclotomic.Eval
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Data.Fintype.EquivFin
import Mathlib.LinearAlgebra.Matrix.Rank

public section

namespace Legendre.Kary.Signed.C22PrimeNewton

open scoped BigOperators
open Legendre.Kary.Signed.C2pNewton

noncomputable section

attribute [local instance] primeFact

/-- Both specializations use the same unspecialized integral polynomial. -/
@[expose] def atValue {R : Type*} [CommRing R] (x : R) : Polynomial ℤ →+* R :=
  (Polynomial.aeval (R := ℤ) x).toRingHom

theorem atValue_X {R : Type*} [CommRing R] (x : R) :
    atValue x Polynomial.X = x :=
  Polynomial.aeval_X x

theorem vanish_at_one {w : ℂ} (hw : IsPrimitiveRoot w 11)
    {f : Polynomial ℤ} (h : atValue w f = 0) : atValue (1 : F) f = 0 := by
  have hd : Polynomial.cyclotomic 11 ℤ ∣ f := by
    rw [Polynomial.cyclotomic_eq_minpoly hw (by decide)]
    exact minpoly.isIntegrallyClosed_dvd (hw.isIntegral (by decide)) h
  have hz : atValue (1 : F) (Polynomial.cyclotomic 11 ℤ) = 0 := by
    change Polynomial.aeval (1 : F) (Polynomial.cyclotomic 11 ℤ) = 0
    rw [Polynomial.aeval_def,Polynomial.eval₂_one_cyclotomic_prime]
    exact ZMod.natCast_self 11
  obtain ⟨g,hg⟩ := hd
  rw [hg,map_mul,hz,zero_mul]

/-- A nonzero reduced determinant suffices. No rank upper bound is
read from a zero determinant of the residue matrix. -/
theorem lift_rows {w : ℂ} (hw : IsPrimitiveRoot w 11)
    {α β : Type*} [Fintype α] [Fintype β] (A : Matrix α β (Polynomial ℤ))
    (hs : Fintype.card α = Fintype.card β)
    (hi : LinearIndependent F (A.map (atValue (1 : F))).row) :
    (A.map (atValue w)).rank = Fintype.card α := by
  classical
  let e : α ≃ β := Fintype.equivOfCardEq hs
  let B := A.submatrix (Equiv.refl α) e
  have hr : (B.map (atValue (1 : F))).rank = Fintype.card α := by
    unfold B
    rw [← Matrix.submatrix_map, Matrix.rank_submatrix]
    exact hi.rank_matrix
  have hu := Matrix.mulVec_surjective_iff_isUnit.mp
    (Matrix.mulVec_surjective_iff_rank_eq_card.mpr hr)
  have hd : (B.map (atValue (1 : F))).det ≠ 0 :=
    ((B.map (atValue (1 : F))).isUnit_iff_isUnit_det.mp hu).ne_zero
  have hn : (B.map (atValue w)).det ≠ 0 := by
    intro he
    apply hd
    change ((atValue w).mapMatrix B).det = 0 at he
    change ((atValue (1 : F)).mapMatrix B).det = 0
    rw [← RingHom.map_det] at he ⊢
    exact vanish_at_one hw he
  have hh := Matrix.rank_of_det_ne_zero hn
  unfold B at hh
  rw [← Matrix.submatrix_map,Matrix.rank_submatrix] at hh
  exact hh

end

end Legendre.Kary.Signed.C22PrimeNewton
