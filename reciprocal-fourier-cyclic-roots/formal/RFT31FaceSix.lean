module

public import RFT31FaceTable
import Mathlib.Algebra.GroupWithZero.Units.Basic

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.Roster.Fifth.Displayed

open NinthRoster NinthRoster.CyclicFibre NinthRoster.LaurentImages
open ThreePower.Circle ThreePower.Circle.Finite29.Dephase
open Mod60 Action.Eighteen TorsionPoint

variable {a : ℂ}

/-- Evaluation of a coefficient pair as a constant plus a multiple of the given root. -/
@[expose] noncomputable def evaluate (a : ℂ) : ℤ × ℤ →+ ℂ where
  toFun p := (p.1 : ℂ) + (p.2 : ℂ) * a
  map_zero' := by simp
  map_add' := by
    intro p q
    change ((p.1 + q.1 : ℤ) : ℂ) + ((p.2 + q.2 : ℤ) : ℂ) * a =
      (p.1 : ℂ) + (p.2 : ℂ) * a + ((q.1 : ℂ) + (q.2 : ℂ) * a)
    rw [Int.cast_add,Int.cast_add]
    ring

theorem cube (ha : IsPrimitiveRoot a 6) : a ^ 3 = -1 := by
  have hn : a ^ 3 - 1 ≠ 0 := sub_ne_zero.mpr (fun h =>
    (by decide : ¬(6 : ℕ) ∣ 3) ((ha.pow_eq_one_iff_dvd 3).mp h))
  have hh : (a ^ 3 - 1) * (a ^ 3 + 1) = 0 := by
    calc
      _ = a ^ 6 - 1 := by ring
      _ = 0 := sub_eq_zero.mpr ha.pow_eq_one
  rw [← sub_eq_zero,sub_neg_eq_add]
  exact (mul_eq_zero.mp hh).resolve_left hn

theorem square (ha : IsPrimitiveRoot a 6) : a ^ 2 = a - 1 := by
  have hn : a + 1 ≠ 0 := by
    intro hz
    have ht : a = -1 := by rw [← sub_eq_zero,sub_neg_eq_add]; exact hz
    have he : a ^ 2 = 1 := by rw [ht]; norm_num
    exact (by decide : ¬(6 : ℕ) ∣ 2) ((ha.pow_eq_one_iff_dvd 2).mp he)
  have hh : (a + 1) * (a ^ 2 - (a - 1)) = 0 := by
    calc
      _ = a ^ 3 + 1 := by ring
      _ = 0 := by rw [cube ha,neg_add_cancel]
  exact sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left hn)

theorem atBin (ha : IsPrimitiveRoot a 6) {r : ℕ} (hr : r < 6) :
    evaluate a (bin r) = a ^ r := by
  have h4 : a ^ 4 = -a := by rw [show (4 : ℕ) = 3+1 by decide,pow_succ,cube ha]; ring
  have h5 : a ^ 5 = 1 - a := by
    calc
      _ = -(a ^ 2) := by rw [show (5 : ℕ) = 4+1 by decide,pow_succ,h4]; ring
      _ = _ := by rw [square ha]; ring
  have hd : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 := by omega
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl <;>
    norm_num [bin,evaluate,square ha,cube ha,h4,h5] <;> ring

theorem atCode (ha : IsPrimitiveRoot a 6) (d : ℤ) :
    evaluate a (code d) = a ^ d := by
  have hn := ha.ne_zero (by decide)
  have hd : ((6 : ℕ) : ℤ) ∣ d % 6 - d := by omega
  have he := (ha.zpow_eq_one_iff_dvd _).mpr hd
  rw [zpow_sub₀ hn, div_eq_one_iff_eq (zpow_ne_zero _ hn)] at he
  rw [code, atBin ha (by omega : (d % 6).toNat < 6), ← zpow_natCast,
    Int.toNat_of_nonneg (by omega : 0 ≤ d % 6)]
  exact he

end Legendre.Kary.Signed.Laurent.FourierNewton.Roster.Fifth.Displayed
