module

public import RFT31FurtherDigits
public import RFT31FurtherInverse
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.GroupWithZero.Basic

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.Roster.Fifth.SixInputs.P30

open NinthRoster Displayed

/-- First colour, second colour, common original signed height, in physical
order j and j+13. False is A. No base is stripped in this table. -/
@[expose] def entry (b : Bool) (j : Fin 13) : ℕ × ℕ × ℤ :=
  if b then
    ([(0,0,0),(5,3,-1),(5,3,-1),(5,3,-1),(1,1,-1),(3,5,-1),(5,3,-1),
      (4,2,0),(2,4,0),(5,3,-1),(1,1,-1),(4,2,0),(1,1,-1)] : List (ℕ × ℕ × ℤ)).get j
  else
    ([(0,4,1),(0,4,1),(0,4,1),(0,0,0),(2,2,1),(2,4,0),(2,2,1),
      (4,0,1),(4,2,0),(2,4,0),(4,0,1),(0,4,1),(2,2,1)] : List (ℕ × ℕ × ℤ)).get j

/-- Time position in the first half of family 30. -/
abbrev early (j : Fin 13) : Time := ZMod.finEquiv 26 (Fin.castAdd 13 j)
/-- Time position in the second half of family 30. -/
abbrev late (j : Fin 13) : Time := ZMod.finEquiv 26 (Fin.natAdd 13 j)

/-- Compare only the two rows of the first further input, slot for slot. -/
theorem labelled (b : Bool) (j : Fin 13) :
    (X 0).color b (early j) = (entry b j).1 ∧
    (X 0).color b (late j) = (entry b j).2.1 ∧
    (X 0).height b (early j) = (entry b j).2.2 ∧
    (X 0).height b (late j) = (entry b j).2.2 := by
  cases b <;> fin_cases j <;> exact ⟨rfl,rfl,rfl,rfl⟩

/-- z is the sixth root, w the common frequency and t the rotated parameter. -/
@[expose] noncomputable def bank (b : Bool) (z w t : ℂ) : ℂ :=
  ∑ j : Fin 13, w ^ j.val * (z ^ (entry b j).1 + w ^ 13 * z ^ (entry b j).2.1) *
    t ^ (entry b j).2.2

private theorem halves (f : Time → ℂ) :
    (∑ j : Time, f j) = ∑ j : Fin 13, (f (early j) + f (late j)) := by
  calc
    _ = ∑ j : Fin (13+13), f (ZMod.finEquiv 26 j) :=
      ((ZMod.finEquiv 26).toEquiv.sum_comp f).symm
    _ = _ := by
      rw [Finset.sum_add_distrib]
      exact Fin.sum_univ_add (a := 13) (b := 13) (fun i => f (ZMod.finEquiv 26 i))

variable {z ω ζ : ℂ}

private theorem separate (hz : z ≠ 0) (a : Fin 6) (b : Bool) (j : Time) :
    z ^ sampleDigit (X 0) a b j =
      z ^ (X 0).color b j * (z ^ a.val) ^ (X 0).height b j := by
  rw [sampleDigit, zpow_add₀ hz, zpow_mul, zpow_natCast, zpow_natCast]

theorem forward (hz : z ≠ 0) (w : ℂ) (a : Fin 6) (b : Bool) :
    (∑ j : Time, w ^ j.val * z ^ sampleDigit (X 0) a b j) =
      bank b z w (z ^ a.val) := by
  rw [halves, bank]
  refine Finset.sum_congr rfl ?_
  intro j _
  obtain ⟨p,r,d,e⟩ := labelled b j
  rw [separate hz a b (early j), separate hz a b (late j), p, r, d, e,
    show (early j).val = j.val by rfl, show (late j).val = 13 + j.val by rfl, pow_add]
  ring

theorem reciprocal (hz : z ≠ 0) (w : ℂ) (a : Fin 6) (b : Bool) :
    (∑ j : Time, (w ^ j.val * z ^ sampleDigit (X 0) a b j)⁻¹) =
      bank b z⁻¹ w⁻¹ (z ^ a.val)⁻¹ := by
  rw [← inv_pow, ← forward (inv_ne_zero hz)]
  refine Finset.sum_congr rfl ?_
  intro j _
  rw [mul_inv_rev, inv_pow, inv_zpow, mul_comm]

/-- Remaining P30 identity only. Each reciprocal bank inverts all three
arguments; in particular the second coefficient is not a second forward sum. -/
theorem via_banks (hζ : IsPrimitiveRoot ζ 60) (hω : IsPrimitiveRoot ω 26)
    (law : ∀ (a : Fin 6) (k : Time),
      let q := ζ ^ 5
      let w := ω ^ k.val
      let t := (q ^ 2) ^ a.val
      let score := fun b => bank b (q ^ 2) w t * bank b (q ^ 2)⁻¹ w⁻¹ t⁻¹
      score false + score true = (54 : ℂ) - (if k = 0 then 52 else 0)) :
    Displayed.samples (X 0) := by
  apply of_banks hζ hω
  intro a k
  dsimp only
  have hz : ζ ^ 10 ≠ 0 := pow_ne_zero _ (hζ.ne_zero (by decide))
  rw [forward hz _ a false, reciprocal hz _ a false,
    forward hz _ a true, reciprocal hz _ a true]
  simpa only [show (ζ ^ 5)^2 = ζ ^ 10 from (pow_mul ζ 5 2).symm] using law a k

end Legendre.Kary.Signed.Laurent.FourierNewton.Roster.Fifth.SixInputs.P30
