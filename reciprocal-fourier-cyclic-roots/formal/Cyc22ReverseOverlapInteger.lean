module

public import Cyc22ReverseOverlapMoments
public import Mathlib.Algebra.Polynomial.Eval.Defs

/-! Use one integer polynomial with all entries and diagonal terms in their original positions. -/

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Reverse.Common

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Twelve

attribute [local instance] primeFact

open Polynomial

/-- Specialize an integer polynomial in any commutative ring. -/
@[expose] noncomputable def atRoot :=
  @Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.IntegralJet.atInt

theorem root_X {L : Type} [CommRing L] (t : L) : atRoot t X = t := by
  rw [atRoot, IntegralJet.atInt, coe_eval₂RingHom, eval₂_X]

theorem map_last {L M : Type} [CommRing L] [CommRing M] (f : L →+* M)
    (w : F → L) (Y : Keys) (t u e : F) :
    f (lastEntry w Y t u e) = lastEntry (fun j => f (w j)) Y t u e := by
  unfold lastEntry
  split_ifs <;> simp [map_ofNat]

theorem map_block_det {L M : Type} [CommRing L] [CommRing M] (f : L →+* M)
    (w : F → L) (H : Fin 3 → F) (E : Fin 4 → F) (Y : Keys) (t u : F) :
    f (block w H E Y t u).det = (block (fun j => f (w j)) H E Y t u).det := by
  rw [RingHom.map_det]
  apply congrArg (fun A : Matrix (Fin 4) (Fin 4) M => A.det)
  ext i j
  change f (block w H E Y t u i j) = block (fun j => f (w j)) H E Y t u i j
  by_cases hi : i.val < 3
  · simp only [block, Matrix.of_apply, dite_eq_left hi]
  · simp only [block, Matrix.of_apply, dite_eq_right hi, map_last]

/-- Integral lift of the literal bordered determinant; X is the character generator. -/
@[expose] noncomputable def integral (H : Fin 3 → F) (E : Fin 4 → F)
    (Y : Keys) (t u : F) : ℤ[X] :=
  (block (fun j => (X : ℤ[X]) ^ j.val) H E Y t u).det

theorem specialized_det {L : Type} [CommRing L] (r : L) (H : Fin 3 → F) (E : Fin 4 → F)
    (Y : Keys) (t u : F) :
    atRoot r (integral H E Y t u) = (block (fun j => r ^ j.val) H E Y t u).det := by
  rw [integral, map_block_det]
  simp only [map_pow, root_X]

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Reverse.Common
