module

public import Cyc22ReverseOverlapProfile
public import Cyc22ReverseDetLow
public import Cyc22ReverseUpdates

/-! The two replacement columns contribute at the same second order. -/

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Reverse.Common

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Twelve

attribute [local instance] primeFact

open Polynomial

variable {Z E : Fin 4 → F} {G : Matrix (Fin 4) (Fin 4) F}
    {Q : Matrix (Fin 4) (Fin 4) F[X]}

/-- The complete relative order-two term of the four-site determinant. -/
@[expose] noncomputable def squareTerm (Z : Fin 4 → F) (p : F) : F :=
  p * secondE Z / 12 + -p * (firstE Z ^ 2 - secondE Z) / 20

theorem Reduced.read (r : Reduced Z E G Q) (a : Aligned E G) :
    Q.det.coeff 0 = (Matrix.vandermonde Z).det ∧ Q.det.coeff 1 = 0 ∧
      Q.det.coeff 2 = squareTerm Z (secondE (negative E)) * (Matrix.vandermonde Z).det := by
  let p := secondE (negative E)
  have w0 (i : Fin 4) : bend Z p i 0 = 0 := rfl
  have w1 (i : Fin 4) : bend Z p i 1 = 0 := rfl
  obtain ⟨b, l, t⟩ := det_low (r.start a) (r.linear a) (r.bending a) w0 w1
  refine ⟨b, l, t.trans ?_⟩
  have two : (fun i => bend Z p i 2) = (fun i => (-p / 12) * Z i ^ 4) := by
    funext i
    simp [bend]
  have three : (fun i => bend Z p i 3) = (fun i => (-p / 20) * Z i ^ 5) := by
    funext i
    simp [bend]
  rw [two,three,update_two,update_three,squareTerm,add_mul]

theorem split_square (p s u x : F) :
    p * (s + u*x) / 12 + -p * ((u+x)^2 - (s+u*x)) / 20 =
      (-p / 20) * x^2 + (p*u/30) * x + (p*s/12 + -p * (u^2 - s)/20) := by
  have h : p*u/30 = (1/12 - 1/20) * p * u := by
    have he : (1/12 - 1/20 : F) = 1/30 := by
      rw [div_sub_div _ _ (by decide : (12 : F) ≠ 0) (by decide : (20 : F) ≠ 0)]
      exact (div_eq_div_iff (by decide) (by decide)).mpr (by decide)
    rw [he]
    ring
  rw [h]
  ring

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Reverse.Common
