module

public import Cyc22BandEight64FullSignedMinor
public import Cyc22BandEight64NoHoleEqualMeanRankUpper
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.AlgebraMap

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.NoHole64
namespace FullSigned

open Polynomial
open scoped BigOperators

noncomputable section

local notation "F₁₁" => ZMod 11
local notation "F₆₇" => ZMod 67

/-- Signed cyclic shifts use the *slot*, not membership of a residue
in an odd set. A repeated column key has two different positions. -/
@[expose] def signedShift (a b : Fin 8 → ℕ) (u : Fin 8 → F₁₁ → ℤ)
    (i j : Fin 8) (t : F₁₁) : ℤ :=
  let z := u j (t - ((a i*b j : ℕ) : F₁₁))
  if i.val < 6 ∨ j.val < 4 then z else -z

/-- Sum of signed shifts at a fixed full-table position. -/
@[expose] def signedSlot (a b : Fin 8 → ℕ) (u : Fin 8 → F₁₁ → ℤ)
    (i : Fin 8) (t : F₁₁) : ℤ := ∑ j, signedShift a b u i j t

private theorem shift_read {ξ : ℂ} (hp : ξ^11 = 1) (a b : Fin 8 → ℕ)
    (u : Fin 8 → F₁₁ → ℤ) (i j : Fin 8) :
    bank ξ a b i j * packetRead ξ (u j) =
      ∑ t, (signedShift a b u i j t : ℂ) * ξ^t.val := by
  let n := a i*b j
  let e : F₁₁ ≃ F₁₁ :=
    ⟨fun k => k + (n : F₁₁),fun k => k - (n : F₁₁),
      fun k => add_sub_cancel_right k _,fun k => sub_add_cancel k _⟩
  rw [packetRead,Finset.mul_sum]
  refine Fintype.sum_equiv e _ _ ?_
  intro k
  change bank ξ a b i j * ((u j k : ℂ) * ξ^k.val) =
    (signedShift a b u i j (k+(n : F₁₁)) : ℂ) * ξ^(k+(n : F₁₁)).val
  have step := phase_nat_mod hp (k.val+n)
  rw [Nat.cast_add,ZMod.natCast_zmod_val,pow_add] at step
  rw [step]
  by_cases h : i.val < 6 ∨ j.val < 4
  · simp only [bank,signedShift,n,ite_eq_left h,add_sub_cancel_right]
    ring
  · simp only [bank,signedShift,n,ite_eq_right h,add_sub_cancel_right,Int.cast_neg]
    ring

private theorem signed_null {ξ : ℂ} (hp : ξ^11 = 1) (a b : Fin 8 → ℕ)
    (u : Fin 8 → F₁₁ → ℤ) (hu : ∀ i t, signedSlot a b u i t = 0) :
    (bank ξ a b).mulVec (fun j => packetRead ξ (u j)) = 0 := by
  funext i
  change (∑ j, bank ξ a b i j * packetRead ξ (u j)) = 0
  calc
    _ = ∑ j, ∑ t, (signedShift a b u i j t : ℂ) * ξ^t.val :=
      Finset.sum_congr rfl (fun j _ => shift_read hp a b u i j)
    _ = 0 := by
      rw [Finset.sum_comm]
      apply Finset.sum_eq_zero
      intro t _
      have h : ∑ j, signedShift a b u i j t = 0 := hu i t
      rw [← Finset.sum_mul,← Int.cast_sum,h,Int.cast_zero,zero_mul]

/-- The anchor is the omitted column of the seven-minor. It is
independently nonzero as an integer polynomial at the split place. -/
theorem signed_certificate {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 11) (a b : Fin 8 → ℕ)
    (u : Fin 8 → F₁₁ → ℤ) (D : Matrix (Fin 7) (Fin 7) F₆₇)
    (hu : ∀ i t, signedSlot a b u i t = 0)
    (anchor : packetRead (9 : F₆₇) (u 2) ≠ 0)
    (hd : ∀ i j, minorSlot a b D i j = if i = j then 1 else 0) :
    (bank ξ a b).det = 0 ∧ 7 ≤ (bank ξ a b).rank := by
  refine ⟨?_,signed_lower hξ a b D hd⟩
  by_contra h
  have unit := (bank ξ a b).isUnit_iff_isUnit_det.mpr (isUnit_iff_ne_zero.mpr h)
  have inj := Matrix.mulVec_injective_iff_isUnit.mpr unit
  have zero := inj ((signed_null hξ.pow_eq_one a b u hu).trans (Matrix.mulVec_zero _).symm)
  have h2 : packetRead ξ (u 2) = 0 := congrFun zero 2
  let P : ℤ[X] := ∑ t, C (u 2 t) * X^t.val
  have read {R : Type} [CommRing R] (z : R) : aeval z P = packetRead z (u 2) := by
    simp [P,packetRead,map_sum]
  exact split_nonzero hξ P (by rw [read]; exact anchor) ((read ξ).trans h2)

end

end FullSigned
end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.NoHole64
