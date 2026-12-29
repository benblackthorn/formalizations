module

public import RFT31NinthSymmetry
public import RFT31NinthCounts
import RFT31CyclicCover
import RFT31RigidGuards

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.NinthRoster.NinthFibre

open RigidTrace

variable {ξ ω : ℂ} {x y : Pair}

/-- Rigid pooled correlation equals 52 at zero and minus two elsewhere. -/
abbrev correct (h : Time) : Prop :=
  ∀ ξ : ℂ, IsPrimitiveRoot ξ 9 →
    autocorrelation (rigid false) ξ h + autocorrelation (rigid true) ξ h =
      if h = 0 then 52 else -2

theorem multiplied {h : Time} (hc : correct h) : correct (3 * h) := by
  intro ξ hξ
  have hz : 3 * h = 0 ↔ h = 0 := by
    exact ⟨fun e => three_unit.mul_right_inj.mp (e.trans (mul_zero _).symm),
      fun e => by rw [e, mul_zero]⟩
  rw [triple_period false hξ, triple_period true hξ]
  simp only [hz]
  exact hc _ (scaled_root hξ four_unit)

theorem negated {h : Time} (hc : correct h) : correct (-h) := by
  intro ξ hξ
  rw [negative_period _ hξ, negative_period _ hξ]
  simp only [neg_eq_zero]
  exact hc _ (scaled_root hξ (show IsUnit (-1 : Phase) from isUnit_one.neg))

theorem every_lag (h : Time) : correct h := by
  refine CyclicFibre.cover (P := correct) ?_ ?_ ?_ ?_ ?_ ?_ multiplied negated h
  · intro ξ _
    rw [zero_lag, zero_lag]
    norm_num
  · intro ξ hξ
    rw [ite_eq_right (by decide : (1 : Time) ≠ 0)]
    exact base_lag hξ lag1
  · intro ξ hξ
    rw [ite_eq_right (by decide : (2 : Time) ≠ 0)]
    exact base_lag hξ lag2
  · intro ξ hξ
    rw [ite_eq_right (by decide : (4 : Time) ≠ 0)]
    exact base_lag hξ lag4
  · intro ξ hξ
    rw [ite_eq_right (by decide : (5 : Time) ≠ 0)]
    exact base_lag hξ lag5
  · intro ξ hξ
    rw [half_lag false hξ, half_lag true hξ, ite_eq_right (by decide : (13 : Time) ≠ 0)]
    norm_num

theorem rigid_pair : validAtRoots rigid := by
  intro ξ hξ h hn
  exact (every_lag h ξ hξ).trans (ite_eq_right hn)

end Legendre.Kary.Signed.Laurent.FourierNewton.NinthRoster.NinthFibre
