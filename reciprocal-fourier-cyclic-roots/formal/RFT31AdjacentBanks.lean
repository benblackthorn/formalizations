module

public import RFT31FurtherDigits
public import RFT31FurtherInverse
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.GroupWithZero.Basic

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.Roster.Fifth.SixInputs.Adjacent

open NinthRoster Displayed

/-- Even time index of an adjacent pair. -/
abbrev evenSlot (j : Fin 13) : Time := ZMod.finEquiv 26 ⟨2*j.val, by omega⟩
/-- Odd time index of an adjacent pair. -/
abbrev oddSlot (j : Fin 13) : Time := ZMod.finEquiv 26 ⟨2*j.val+1, by omega⟩

private def interlace : Equiv.Perm (Fin 26) where
  toFun j := ⟨if j.val < 13 then 2*j.val else 2*(j.val-13)+1, by split <;> omega⟩
  invFun j := ⟨j.val/2 + 13*(j.val%2), by omega⟩
  left_inv j := by
    apply Fin.ext
    let n := if j.val < 13 then 2*j.val else 2*(j.val-13)+1
    change n/2 + 13*(n%2) = j.val
    dsimp only [n]
    split <;> omega
  right_inv j := by
    apply Fin.ext
    let n := j.val/2 + 13*(j.val%2)
    change (if n < 13 then 2*n else 2*(n-13)+1) = j.val
    dsimp only [n]
    split <;> omega

private theorem adjacent (f : Time → ℂ) :
    (∑ j : Time, f j) = ∑ j : Fin 13, (f (evenSlot j) + f (oddSlot j)) := by
  let g (j : Fin 26) := f (ZMod.finEquiv 26 (interlace j))
  calc
    _ = ∑ j : Fin (13+13), g j :=
      ((interlace.trans (ZMod.finEquiv 26).toEquiv).sum_comp f).symm
    _ = (∑ j : Fin 13, g (Fin.castAdd 13 j)) + ∑ j : Fin 13, g (Fin.natAdd 13 j) :=
      Fin.sum_univ_add (a := 13) (b := 13) g
    _ = _ := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl ?_
      intro j _
      have h₀ : interlace (Fin.castAdd 13 j) = ⟨2*j.val, by omega⟩ := by
        apply Fin.ext
        change (if j.val < 13 then 2*j.val else 2*(j.val-13)+1) = 2*j.val
        exact ite_eq_left j.isLt
      have h₁ : interlace (Fin.natAdd 13 j) = ⟨2*j.val+1, by omega⟩ := by
        apply Fin.ext
        change (if 13+j.val < 13 then 2*(13+j.val) else 2*(13+j.val-13)+1) = 2*j.val+1
        split <;> omega
      dsimp only [g]
      rw [h₀,h₁]

/-- Original signed letters, grouped by adjacent indices. The second term
takes exactly one extra w, not its inverse. No height equality is required. -/
@[expose] noncomputable def bank (i : Fin 6) (b : Bool) (z w t : ℂ) : ℂ :=
  ∑ j : Fin 13, (w^2)^j.val *
    (z ^ (X i).color b (evenSlot j) * t ^ (X i).height b (evenSlot j) +
      w * (z ^ (X i).color b (oddSlot j) * t ^ (X i).height b (oddSlot j)))

private theorem split_digit {z : ℂ} (hz : z ≠ 0) (i a : Fin 6) (b : Bool) (j : Time) :
    z ^ sampleDigit (X i) a b j =
      z ^ (X i).color b j * (z ^ a.val) ^ (X i).height b j := by
  rw [sampleDigit, zpow_add₀ hz, zpow_mul, zpow_natCast, zpow_natCast]

theorem forward {z : ℂ} (hz : z ≠ 0) (i a : Fin 6) (b : Bool) (w : ℂ) :
    (∑ j : Time, w^j.val * z ^ sampleDigit (X i) a b j) = bank i b z w (z^a.val) := by
  rw [adjacent, bank]
  refine Finset.sum_congr rfl ?_
  intro j _
  rw [split_digit hz i a b (evenSlot j), split_digit hz i a b (oddSlot j),
    show (evenSlot j).val = 2*j.val by rfl, show (oddSlot j).val = 2*j.val+1 by rfl,
    pow_add, pow_mul]
  ring

theorem reverse_bank {z : ℂ} (hz : z ≠ 0) (i a : Fin 6) (b : Bool) (w : ℂ) :
    (∑ j : Time, (w^j.val * z ^ sampleDigit (X i) a b j)⁻¹) =
      bank i b z⁻¹ w⁻¹ (z^a.val)⁻¹ := by
  rw [← inv_pow, ← forward (inv_ne_zero hz)]
  refine Finset.sum_congr rfl ?_
  intro j _
  rw [mul_inv_rev, inv_pow, inv_zpow, mul_comm]

end Legendre.Kary.Signed.Laurent.FourierNewton.Roster.Fifth.SixInputs.Adjacent
