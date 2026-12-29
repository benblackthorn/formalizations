module

public import RFT31ChannelsImaginary

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.T39Channels

open BoundaryFibre NinthRoster NinthRoster.CyclicFibre T39Parity T39Orbit

variable {ω u : ℂ} {w P : Time → ℂ} {T : Finset Time} {n : ℕ}
  {z i : R} {d b c : Bool}

attribute [local instance] Legendre.Kary.Signed.Laurent.FourierNewton.T39Orbit.primeOrbitStatement

/-- Half of the even-lag coefficient. -/
abbrev halfE (d : Bool) (i : R) := evenLag d i / 2
/-- Unit correction at residue one. -/
abbrev pivot (i : R) : ℤ := if i = 1 then 1 else 0
/-- Corrected half of the symmetric odd-lag coefficient on residues zero through six. -/
abbrev halfO (d : Bool) (i : R) :=
  if i.val ≤ 6 then (oddReal d i + oddReal d (-i) - pivot i) / 2 else 0
/-- Remainder after subtracting the doubled half and the unit correction. -/
abbrev skewO (d : Bool) (i : R) := oddReal d i - (2 * halfO d i + pivot i)

theorem twiceEven : ∀ d : Bool, ∀ i : R, 2 * halfE d i = evenLag d i := by decide
theorem skewOdd : ∀ d : Bool, ∀ i : R, i ≠ 0 → skewO d (-i) = -skewO d i := by
  decide

/-- Skew remainder weighted by the mask imbalance away from zero. -/
abbrev correction (d : Bool) (T : Finset Time) (z i : R) :=
  if i = 0 then 0 else diff T (z/i) * skewO d i

theorem cancelSkew (hf : flat d T n) (z : R) :
    (∑ i : R, correction d T z i) = 0 := by
  let e : R ≃ R := ⟨fun j => -j,fun j => -j,neg_neg,neg_neg⟩
  have hn (i : R) : correction d T z (e i) = -correction d T z i := by
    change correction d T z (-i) = _
    by_cases h : i = 0
    · rw [h,neg_zero]
      simp [correction]
    rw [correction,correction,ite_eq_right (neg_ne_zero.mpr h),ite_eq_right h,
      div_neg,mirror hf,skewOdd d i h,mul_neg]
  have h := e.sum_comp (correction d T z)
  simp only [hn,Finset.sum_neg_distrib] at h
  omega

end Legendre.Kary.Signed.Laurent.FourierNewton.T39Channels
