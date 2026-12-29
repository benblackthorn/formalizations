module

import Mathlib.Algebra.BigOperators.Field
public import Cyc22SixSingleHomSlope

/-! A nonzero complex dependence really admits the required split and normalization. -/

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.SevenOne.SixSingle

open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

variable {q : C22ProjectiveRoot} {M D : Finset F} {y k l : F}
  {C : F → ℂ} {a b : ℂ}

/-- If the split colour coefficient vanishes, the signed relation is zero
also on both holes. Recover all six coefficients from the full transform. -/
theorem colour_ne (hl : l ≠ 0) (hk : k ≠ 0) (hoff : y+k ∉ M)
    (hm : M.card = 6) (hd : PowerMask D l) (hc : D.card = 4)
    (h : SignedChild q M D y k l C a b) : a ≠ 0 := by
  intro ha
  have ho : Homogeneous q M D y k l C b := by
    intro w hw hw'
    rw [← h.1 w hw hw', ha, zero_mul]
  obtain ⟨hb, hh⟩ := homogeneous_coefficients q hl ho hoff hd hc hk hm
  have hz := homogeneous_diagonal q hl ho hoff hd hc
  rw [hh, zero_mul, add_zero] at hz
  have hv (w : F) : mix q M D y k C b w = 0 := by
    by_cases hw : w = 0
    · rw [hw, hz, hb, mul_zero]
    by_cases hw' : w = l
    · rw [hw', hh]
    exact ho w hw hw'
  have hs (w : F) : signal q M y C w = 0 := by
    simpa [mix, hb] using hv w
  exact h.2 ⟨ha, hb, fun r hr => signal_recover q C hr hs⟩

theorem normalize_signed (hl : l ≠ 0) (hk : k ≠ 0) (hoff : y+k ∉ M)
    (hm : M.card = 6) (hd : PowerMask D l) (hc : D.card = 4)
    (h : SignedChild q M D y k l C a b) :
    OldEquations q M D y k l (fun r => C r / a) (b / a) := by
  have ha := colour_ne hl hk hoff hm hd hc h
  intro w hw hw'
  have hf : signal q M y (fun r => C r / a) w = signal q M y C w / a := by
    simp only [signal, Finset.sum_div, div_mul_eq_mul_div]
  rw [residueError, hf]
  have hg : digit D w = mix q M D y k C b w / a := by
    apply (eq_div_iff ha).mpr
    rw [mul_comm, h.1 w hw hw']
  calc
    _ = digit D w - mix q M D y k C b w / a := by unfold mix; ring
    _ = 0 := by rw [← hg, sub_self]

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.SevenOne.SixSingle

end
