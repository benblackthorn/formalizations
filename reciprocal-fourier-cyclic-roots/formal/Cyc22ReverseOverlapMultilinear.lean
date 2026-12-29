module

import Cyc22ReverseOverlapReduction
public import Cyc22ReverseOverlapInsertion

/-! Specialize row multilinearity at the three holes plus each short-only label. -/

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Reverse.Common

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Twelve

attribute [local instance] primeFact

open Polynomial

theorem det_update_sum (A : Matrix (Fin 4) (Fin 4) F[X]) (v : F → Fin 4 → F[X])
    (Y : Keys) :
    (A.updateRow 3 (∑ x ∈ Y, v x)).det = ∑ x ∈ Y, (A.updateRow 3 (v x)).det := by
  induction Y using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty]
    simpa only [zero_smul, zero_mul] using Matrix.det_updateRow_smul A 3 (0 : F[X]) 0
  | @insert x Y hx ih =>
    rw [Finset.sum_insert hx, Finset.sum_insert hx, Matrix.det_updateRow_add, ih]

theorem split_last (H : Fin 3 → F) (E : Fin 4 → F) (Y : Keys) (t u : F) :
    (block pulse H E Y t u).det =
      2 * ∑ x ∈ Y, (pulse (x*t) - pulse (x*u)) * (packet (append H x) E).det := by
  have h := congrArg ((block pulse H E Y t u).updateRow 3) (last_vector H E Y t u)
  rw [Matrix.updateRow_eq_self] at h
  rw [h, Matrix.det_updateRow_smul, det_update_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro x _
  rw [Matrix.det_updateRow_smul, insert_last]

theorem Vanishes.split {q : C22ProjectiveRoot} {H : Fin 3 → F} {E : Fin 4 → F}
    {Y D : Keys} (z : Vanishes q H E Y D) {t u : F} (ht : t ∈ D) (hu : u ∈ D) :
    (X : F[X]) ^ 11 ∣
      2 * ∑ x ∈ Y, (pulse (x*t) - pulse (x*u)) * (packet (append H x) E).det := by
  rw [← split_last]
  exact z.eleven ht hu x_dvd

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Reverse.Common
