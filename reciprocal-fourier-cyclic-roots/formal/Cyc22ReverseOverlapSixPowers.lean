module

public import Cyc22ReverseOverlapReduced
public import Cyc22ReverseOverlapMultilinear

/-! Keep one multiplier across the last-row sum and remove exactly six common powers. -/

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Reverse.Common

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Twelve

attribute [local instance] primeFact

open Polynomial

variable {E Z : Fin 4 → F} {G : Matrix (Fin 4) (Fin 4) F}
  {Q : Matrix (Fin 4) (Fin 4) F[X]}

theorem diagonal_six :
    (Matrix.diagonal (fun j : Fin 4 => (X : F[X]) ^ j.val)).det = X ^ 6 := by
  rw [Matrix.det_diagonal, Fin.prod_univ_four]
  change (X : F[X]) ^ 0 * X ^ 1 * X ^ 2 * X ^ 3 = X ^ 6
  ring

theorem Reduced.common (r : Reduced Z E G Q) :
    (packet Z E).det * (constantMatrix G).det = Q.det * X ^ 6 := by
  have eq : packet Z E * constantMatrix G =
      Q * Matrix.diagonal (fun j : Fin 4 => (X : F[X]) ^ j.val) := by
    apply Matrix.ext
    intro i j
    rw [Matrix.mul_diagonal]
    exact r i j
  rw [← Matrix.det_mul, eq, Matrix.det_mul, diagonal_six]

theorem remove_six {A : F[X]} (h : (X : F[X]) ^ 11 ∣ 2 * (A * X ^ 6))
    {n : ℕ} (hn : n ≤ 4) : A.coeff n = 0 := by
  have u := X_pow_dvd_iff.mp h (n+6) (by omega)
  have two : (2 : F[X]) = C (2 : F) := by rw [map_ofNat]
  rw [two, coeff_C_mul, coeff_mul_X_pow] at u
  exact (mul_eq_zero.mp u).resolve_left (by decide)

theorem Vanishes.low {q : C22ProjectiveRoot} {H : Fin 3 → F} {Y D : Keys}
    (z : Vanishes q H E Y D) {t u : F} (ht : t ∈ D) (hu : u ∈ D)
    (B : F → Matrix (Fin 4) (Fin 4) F[X]) (r : ∀ x, Reduced (append H x) E G (B x))
    {n : ℕ} (hn : n ≤ 4) :
    (∑ x ∈ Y, (pulse (x*t) - pulse (x*u)) * (B x).det).coeff n = 0 := by
  refine remove_six ?_ hn
  have y := dvd_mul_of_dvd_left (z.split ht hu) (constantMatrix G).det
  rw [mul_assoc, Finset.sum_mul] at y
  rw [Finset.sum_mul]
  simp only [mul_assoc, fun x => (r x).common] at y
  simpa only [mul_assoc] using y

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Reverse.Common
