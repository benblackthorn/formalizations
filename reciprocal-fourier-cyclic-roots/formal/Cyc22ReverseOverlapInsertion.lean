module

public import Cyc22ReverseExp
public import Mathlib.LinearAlgebra.Matrix.RowCol

/-! Specialize only after retaining the complete signed integer equation. -/

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Reverse.Common

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Twelve

attribute [local instance] primeFact

open Polynomial

/-- Actual residue translated into a polynomial wave at the retained truncated exponential. -/
@[expose] noncomputable def pulse (r : F) : F[X] := truncExp ^ r.val

/-- The last raw row becomes a linear combination of ordinary wave rows in characteristic 11. -/
theorem reduce_last (Y : Keys) (t u e : F) :
    lastEntry pulse Y t u e =
      2 * ∑ x ∈ Y, (pulse (x*t) - pulse (x*u)) * pulse (-(x*e)) := by
  have h : (11 : F[X]) = 0 := by
    simpa only [map_ofNat, map_zero] using congrArg (C : F →+* F[X]) (by decide : (11 : F) = 0)
  rw [lastEntry, h, zero_mul, sub_zero]
  congr 1
  apply Finset.sum_congr rfl
  intro x _
  exact mul_comm _ _

/-- Append the variable fourth row, retaining the order of the three actual holes. -/
@[expose] def append (H : Fin 3 → F) (x : F) (i : Fin 4) : F :=
  if hi : i.val < 3 then H ⟨i.val, hi⟩ else x

/-- The ordered wave matrix with the same sign as the three omitted-label equations. -/
@[expose] noncomputable def packet (Z E : Fin 4 → F) : Matrix (Fin 4) (Fin 4) F[X] :=
  Matrix.of fun i j => pulse (-(Z i * E j))

theorem insert_last (H : Fin 3 → F) (E : Fin 4 → F) (Y : Keys) (t u x : F) :
    (block pulse H E Y t u).updateRow 3 (fun j => pulse (-(x * E j))) =
      packet (append H x) E := by
  apply Matrix.ext
  intro i j
  rw [Matrix.updateRow_apply, block, packet, Matrix.of_apply, Matrix.of_apply, append]
  by_cases e : i = 3
  · subst i
    simp
  · have h : i.val < 3 := by omega
    rw [ite_eq_right e, dite_eq_left h, dite_eq_left h]

theorem last_vector (H : Fin 3 → F) (E : Fin 4 → F) (Y : Keys) (t u : F) :
    block pulse H E Y t u 3 =
      (2 : F[X]) • ∑ x ∈ Y, (pulse (x*t) - pulse (x*u)) •
        (fun j => pulse (-(x * E j))) := by
  funext j
  rw [block, Matrix.of_apply, dite_eq_right (by decide : ¬ (3 : Fin 4).val < 3),
    reduce_last]
  simp only [Pi.smul_apply, smul_eq_mul, Finset.sum_apply]

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Reverse.Common
