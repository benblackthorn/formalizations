module

public import RFCompactVariable
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.RingTheory.NoetherNormalization

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Compactness

open MvPolynomial

variable {A : Type*} [CommRing A] [Algebra ℂ A] [Algebra.FiniteType ℂ A]

theorem no_variable (h : BoundedReadings A) {s : ℕ}
    (g : MvPolynomial (Fin s) ℂ →ₐ[ℂ] A) (hi : Function.Injective g) (hf : g.Finite) :
    s = 0 := by
  by_contra hn
  let i : Fin s := ⟨0, Nat.pos_of_ne_zero hn⟩
  obtain ⟨M, hM⟩ := h (g (X i))
  obtain ⟨φ, he⟩ := arbitrary_value g hi hf i (↑(M + 1) : ℂ)
  have hv := hM φ
  rw [he, Complex.norm_real, Real.norm_eq_abs] at hv
  exact (not_le_of_gt (lt_add_one M)) ((le_abs_self _).trans hv)

/-- A finite-type complex algebra with elementwise bounded complex
characters is finite dimensional, including its nilpotents. -/
theorem finite_of_bounded (h : BoundedReadings A) : Module.Finite ℂ A := by
  apply RingHom.finite_algebraMap.mp
  rcases subsingleton_or_nontrivial A with ht | ht
  · exact RingHom.Finite.of_surjective _ fun a => ⟨0, Subsingleton.elim _ _⟩
  obtain ⟨s, g, hi, hf⟩ := exists_finite_inj_algHom_of_fg ℂ A
  have he := no_variable h g hi hf
  subst s
  have hc : (algebraMap ℂ (MvPolynomial (Fin 0) ℂ)).Finite := by
    have heq := (isEmptyRingEquiv ℂ (Fin 0)).symm.finite
    rw [isEmptyRingEquiv_symm_toRingHom] at heq
    exact heq
  have hcomp : algebraMap ℂ A = g.toRingHom.comp (algebraMap ℂ (MvPolynomial (Fin 0) ℂ)) :=
    RingHom.ext fun x => (g.commutes x).symm
  rw [hcomp]
  have hfg : g.toRingHom.Finite := hf
  exact hfg.comp hc

end Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Compactness
