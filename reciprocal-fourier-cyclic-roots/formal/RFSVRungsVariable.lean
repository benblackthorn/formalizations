module

public import RFSVRungsTranslated
public import RFSVRungsPrefix
import Mathlib.Algebra.Polynomial.Coeff

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.MarkedFiniteModel.Koszul

open Polynomial

variable {A ι : Type*} [CommRing A] {d : ℕ}

/-- Power of an enumerated translated variable, extended by zero past the list. -/
noncomputable def powerWord (p : ι → A) (e : Fin d ↪ ι) (N : ι → ℕ) (j : ℕ) :
    MvPolynomial ι A :=
  if hj : j < d then translated p (e ⟨j, hj⟩) ^ N (e ⟨j, hj⟩) else 0

theorem powerWord_at (p : ι → A) (e : Fin d ↪ ι) (N : ι → ℕ) (j : ℕ) (hj : j < d) :
    powerWord p e N j = translated p (e ⟨j, hj⟩) ^ N (e ⟨j, hj⟩) := by
  rw [powerWord, dite_eq_left hj]

/-- Distinctness of the preceding slots is essential. They become constants,
so the coefficient projection kills the old ideal. -/
theorem prior_killed [DecidableEq ι] (a : A) (p : ι → A) (e : Fin d ↪ ι) (N : ι → ℕ)
    (k : ℕ) (hk : k < d) :
    initialIdeal (MvPolynomial.C a) (powerWord p e N) k ≤
      RingHom.ker (freeSlot p (e ⟨k, hk⟩)
        (initialIdeal (MvPolynomial.C a) (powerWord p e N) k)) := by
  let I := initialIdeal (MvPolynomial.C a) (powerWord p e N) k
  have hi := initial_contains (MvPolynomial.C a) (powerWord p e N) k
  apply initial_le
  · rw [RingHom.mem_ker, slot_scalar, Ideal.Quotient.eq_zero_iff_mem.mpr hi.1, map_zero]
  · intro j hj
    have hjd := Nat.lt_trans hj hk
    have he : e ⟨j, hjd⟩ ≠ e ⟨k, hk⟩ := by
      intro h
      exact Nat.ne_of_lt hj (congrArg Fin.val (e.injective h))
    have hz : Ideal.Quotient.mk I (powerWord p e N j) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (hi.2 j hj)
    rw [powerWord_at p e N j hjd, map_pow] at hz
    rw [RingHom.mem_ker, powerWord_at p e N j hjd, map_pow, slot_other _ _ _ _ he,
      ← map_pow, hz, map_zero]

/-- No domain or reducedness assumption on the quotient by the earlier powers. -/
theorem prior_regular (a : A) (p : ι → A) (e : Fin d ↪ ι) (N : ι → ℕ)
    (k : ℕ) (hk : k < d) (x : MvPolynomial ι A)
    (hx : powerWord p e N k * x ∈ initialIdeal (MvPolynomial.C a) (powerWord p e N) k) :
    x ∈ initialIdeal (MvPolynomial.C a) (powerWord p e N) k := by
  classical
  let I := initialIdeal (MvPolynomial.C a) (powerWord p e N) k
  let i := e ⟨k, hk⟩
  have hz := RingHom.mem_ker.mp (prior_killed a p e N k hk hx)
  rw [map_mul, powerWord_at p e N k hk, map_pow, slot_self] at hz
  have he : freeSlot p i I x = 0 := by
    apply Polynomial.mul_X_pow_eq_zero (n := N i)
    rw [mul_comm]
    exact hz
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  rw [← slot_retract p i I, RingHom.comp_apply, he, map_zero]

end Legendre.Kary.Signed.Laurent.FourierNewton.MarkedFiniteModel.Koszul
