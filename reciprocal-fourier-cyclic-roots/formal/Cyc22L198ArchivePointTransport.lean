module

public import Cyc22L198ArchivedStatement

import Mathlib.RingTheory.SimpleRing.Basic

public section

namespace RF.CyclicRootRoles.At22.Nearby
open MvPolynomial
open RFPalomar.Boundary (polynomialPointIdeal PolynomialPointAlgebra)
noncomputable section

/-- Insert a polynomial into the actual archived local quotient. -/
def archivePointPolynomial {σ : Type*} (F : σ → MvPolynomial σ ℂ) (a : σ → ℂ) :
    MvPolynomial σ ℂ →ₐ[ℂ] PolynomialPointAlgebra F a :=
  let P := MvPolynomial σ ℂ
  let S := Localization.AtPrime (polynomialPointIdeal a)
  let J := Ideal.span (Set.range (fun j => algebraMap P S (F j)))
  (Ideal.Quotient.mkₐ ℂ J).comp (IsScalarTower.toAlgHom ℂ P S)

theorem archive_point_polynomial_row_zero {σ : Type*} (F : σ → MvPolynomial σ ℂ)
    (a : σ → ℂ) (j : σ) : archivePointPolynomial F a (F j) = 0 :=
  Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨j, rfl⟩)

/-- Evaluation of the unreduced local polynomial quotient at its actual zero. -/
def archivePointEvaluation {σ : Type*} (F : σ → MvPolynomial σ ℂ) (a : σ → ℂ)
    (zero : ∀ j, eval a (F j) = 0) : PolynomialPointAlgebra F a →ₐ[ℂ] ℂ := by
  let P := MvPolynomial σ ℂ
  let p := polynomialPointIdeal a
  let S := Localization.AtPrime p
  let J := Ideal.span (Set.range (fun j => algebraMap P S (F j)))
  have units (u : p.primeCompl) : IsUnit (aeval a (u : P)) :=
    isUnit_iff_ne_zero.mpr u.property
  let e : S →ₐ[ℂ] ℂ := IsLocalization.liftAlgHom units
  have killed : J ≤ RingHom.ker e.toRingHom := by
    apply Ideal.span_le.mpr
    rintro _ ⟨j, rfl⟩
    change IsLocalization.liftAlgHom units (algebraMap P S (F j)) = 0
    rw [IsLocalization.liftAlgHom_apply, IsLocalization.lift_eq]
    exact zero j
  exact Ideal.Quotient.liftₐ J e fun f hf => killed hf

theorem archive_point_evaluation_read {σ : Type*} (F : σ → MvPolynomial σ ℂ)
    (a : σ → ℂ) (zero : ∀ j, eval a (F j) = 0) (f : MvPolynomial σ ℂ) :
    archivePointEvaluation F a zero (archivePointPolynomial F a f) = eval a f := by
  let P := MvPolynomial σ ℂ
  let p := polynomialPointIdeal a
  let S := Localization.AtPrime p
  have units (u : p.primeCompl) : IsUnit (aeval a (u : P)) :=
    isUnit_iff_ne_zero.mpr u.property
  change IsLocalization.liftAlgHom units (algebraMap P S f) = eval a f
  rw [IsLocalization.liftAlgHom_apply, IsLocalization.lift_eq]
  rfl

/-- A polynomial nonzero at the center stays a unit in the full local quotient. -/
theorem archive_point_polynomial_unit {σ : Type*} (F : σ → MvPolynomial σ ℂ)
    (a : σ → ℂ) (f : MvPolynomial σ ℂ) (hf : eval a f ≠ 0) :
    IsUnit (archivePointPolynomial F a f) := by
  let P := MvPolynomial σ ℂ
  let p := polynomialPointIdeal a
  let S := Localization.AtPrime p
  let J := Ideal.span (Set.range (fun j => algebraMap P S (F j)))
  have hu : IsUnit (algebraMap P S f) :=
    (IsLocalization.AtPrime.isUnit_to_map_iff S p f).mpr hf
  exact hu.map (Ideal.Quotient.mk J)

set_option maxHeartbeats 1800000 in
/-- Transport scalar length from a native stalk via the exact polynomial
maps and the matched evaluation characters. All denominators are units
at this point, and the receiving map is onto the full unreduced quotient. -/
def archivePointScalarOfNative {σ A : Type*} [CommRing A] [Algebra ℂ A]
    (F : σ → MvPolynomial σ ℂ) (a : σ → ℂ) (zero : ∀ j, eval a (F j) = 0)
    (native : A →ₐ[ℂ] ℂ)
    (insert : MvPolynomial σ ℂ →ₐ[ℂ] A)
    (f : A →ₐ[ℂ] PolynomialPointAlgebra F a)
    (matched : (archivePointEvaluation F a zero).comp f = native)
    (read : ∀ r, f (insert r) = archivePointPolynomial F a r)
    (scalar :
      let p := RingHom.ker native.toRingHom
      letI : p.IsPrime := RingHom.ker_isPrime native.toRingHom
      Localization.AtPrime p ≃ₐ[ℂ] ℂ) :
    PolynomialPointAlgebra F a ≃ₐ[ℂ] ℂ := by
  let P := MvPolynomial σ ℂ
  let p := polynomialPointIdeal a
  let S := Localization.AtPrime p
  let J := Ideal.span (Set.range (fun j => algebraMap P S (F j)))
  let T := PolynomialPointAlgebra F a
  let q := Ideal.Quotient.mk J
  let v := archivePointEvaluation F a zero
  letI : Nontrivial T := ⟨⟨0, 1, fun h =>
    zero_ne_one (by simpa only [map_zero, map_one] using congrArg v h)⟩⟩
  letI : IsLocalRing T := IsLocalRing.of_surjective' q Ideal.Quotient.mk_surjective
  have v_surj : Function.Surjective v := by
    intro r
    exact ⟨algebraMap ℂ T r, (v.commutes r).trans rfl⟩
  have vmax : RingHom.ker v.toRingHom = IsLocalRing.maximalIdeal T :=
    IsLocalRing.ker_eq_maximalIdeal (R := T) (K := ℂ) v.toRingHom v_surj
  let n := RingHom.ker native.toRingHom
  letI : n.IsPrime := RingHom.ker_isPrime native.toRingHom
  let N := Localization.AtPrime n
  have f_units (s : n.primeCompl) : IsUnit (f (s : A)) := by
    apply (IsLocalRing.notMem_maximalIdeal (R := T) (x := f (s : A))).mp
    rw [← vmax]
    have h := DFunLike.congr_fun matched (s : A)
    change v (f (s : A)) = native s at h
    change v (f (s : A)) ≠ 0
    rw [h]
    exact s.property
  let L : N →ₐ[ℂ] T :=
    IsLocalization.liftAlgHom (M := n.primeCompl) (S := N) (P := T) (f := f) f_units
  have Lread (r : A) : L (algebraMap A N r) = f r := by
    simp only [L, IsLocalization.liftAlgHom_apply, IsLocalization.lift_eq]
    rfl
  have onto : Function.Surjective L := by
    intro z
    obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective (I := J) z
    obtain ⟨r, s, hrs⟩ := IsLocalization.exists_mk'_eq p.primeCompl b
    have es : native (insert (s : P)) = eval a (s : P) := by
      have eq := DFunLike.congr_fun matched (insert (s : P))
      change v (f (insert (s : P))) = native (insert (s : P)) at eq
      rw [read, archive_point_evaluation_read] at eq
      exact eq.symm
    let d : n.primeCompl := ⟨insert (s : P), by
      change native (insert (s : P)) ≠ 0
      rw [es]
      exact s.property⟩
    let z' := IsLocalization.mk' N (insert r) d
    refine ⟨z', ?_⟩
    apply (f_units d).mul_right_cancel
    calc
      _ = L (z' * algebraMap A N (d : A)) := by rw [map_mul, Lread]
      _ = f (insert r) := by rw [show z' * algebraMap A N (d : A) =
        algebraMap A N (insert r) from IsLocalization.mk'_spec N (insert r) d, Lread]
      _ = q (algebraMap P S r) := read r
      _ = q (IsLocalization.mk' S r s) * q (algebraMap P S (s : P)) := by
        rw [← map_mul, IsLocalization.mk'_spec]
      _ = z * f (d : A) := by
        rw [hrs, hb]
        exact congrArg (fun x : T => z * x) (read (s : P)).symm
  let c : ℂ →ₐ[ℂ] T := L.comp scalar.symm.toAlgHom
  exact (AlgEquiv.ofBijective c ⟨c.toRingHom.injective, onto.comp scalar.symm.surjective⟩).symm

end
end RF.CyclicRootRoles.At22.Nearby
