module

public import Cyc22ReverseOverlapCorrections
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Data.Matrix.Mul

/-! Divide numbered columns in the polynomial ring without ever inverting X. -/

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Reverse.Common

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Twelve

attribute [local instance] primeFact

open Polynomial

variable {E Z : Fin 4 → F} {G : Matrix (Fin 4) (Fin 4) F}
  {Q : Matrix (Fin 4) (Fin 4) F[X]}

/-- Column j was divided by exactly X to the power j; this records the original equality. -/
abbrev Reduced (Z E : Fin 4 → F) (G : Matrix (Fin 4) (Fin 4) F)
    (Q : Matrix (Fin 4) (Fin 4) F[X]) : Prop :=
  ∀ i j, (packet Z E * constantMatrix G) i j = Q i j * X ^ j.val

theorem Aligned.reduces (a : Aligned E G) (Z : Fin 4 → F) :
    ∃ Q, Reduced Z E G Q := by
  have dvd (i j : Fin 4) :
      (X : F[X]) ^ j.val ∣ (packet Z E * constantMatrix G) i j := by
    apply X_pow_dvd_iff.mpr
    intro n hn
    exact a.early Z i j (lt_trans hn j.isLt) (ne_of_lt hn)
  have has (i j : Fin 4) : ∃ v : F[X], (packet Z E * constantMatrix G) i j =
      v * X ^ j.val := by
    obtain ⟨v, eq⟩ := dvd i j
    exact ⟨v, eq.trans (mul_comm _ _)⟩
  choose g hg using has
  exact ⟨Matrix.of g, hg⟩

theorem Reduced.shift (r : Reduced Z E G Q) (i j : Fin 4) (n : ℕ) :
    (Q i j).coeff n = ((packet Z E * constantMatrix G) i j).coeff (n + j.val) := by
  rw [r i j, coeff_mul_X_pow]

theorem Reduced.start (r : Reduced Z E G Q) (a : Aligned E G) (i j : Fin 4) :
    (Q i j).coeff 0 = Matrix.vandermonde Z i j := by
  rw [r.shift, zero_add, a.leading, Matrix.vandermonde_apply]

theorem Reduced.linear (r : Reduced Z E G Q) (a : Aligned E G) (i j : Fin 4) :
    (Q i j).coeff 1 = 0 := by
  rw [r.shift, a.next_zero]

theorem Reduced.bending (r : Reduced Z E G Q) (a : Aligned E G) (i j : Fin 4) :
    (Q i j).coeff 2 = bend Z (secondE (negative E)) i j := by
  rw [r.shift, a.quadratic]

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Reverse.Common
