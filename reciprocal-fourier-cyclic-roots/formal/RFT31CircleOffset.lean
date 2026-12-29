module

public import RFT31CircleLiteral
import Mathlib.Algebra.GroupWithZero.Units.Basic

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.ThreePower.Circle

open CongruenceTorus CongruenceTorus.Indexed Amplitude

variable {n : ℕ} [NeZero n] {s r : ℕ} {t : ℂ} {i k : ℤ}
variable {c d : ZMod n → ℂ} {h l : ZMod n → ℤ}

omit [NeZero n] in
theorem reindex (hc : fixedOrder c (period s)) (hi : interval h i r) :
    narrow s r (centered c h i) := by
  refine ⟨hc, fun j => ?_⟩
  have hj := hi j
  change (h j - i).toNat ≤ r
  omega

omit [NeZero n] in
theorem read_entry (hi : interval h i r) (ht : t ≠ 0) (j : ZMod n) :
    original c h t j = t ^ i * atPhase (centered c h i) t j := by
  have hj := hi j
  have e : h j = i + ((h j - i).toNat : ℤ) := by omega
  change c j * t ^ h j = t ^ i * (c j * t ^ (h j - i).toNat)
  conv_lhs => rw [e, zpow_add₀ ht, zpow_natCast]
  exact mul_left_comm _ _ _

theorem offset_nonzero (ht : t ≠ 0) (i : ℤ) : t ^ i ≠ 0 := zpow_ne_zero _ ht

theorem read_lag (hi : interval h i r) (ht : t ≠ 0) :
    lag (original c h t) = lag (atPhase (centered c h i) t) := by
  funext j
  apply Finset.sum_congr rfl
  intro b _
  rw [read_entry hi ht, read_entry hi ht, mul_div_mul_left _ _ (offset_nonzero ht i)]

theorem read_pair (hi : interval h i r) (hk : interval l k r) (ht : t ≠ 0) :
    mating (original c h t) (original d l t) ↔
    mating (atPhase (centered c h i) t) (atPhase (centered d l k) t) := by
  unfold mating
  rw [read_lag hi ht, read_lag hk ht]

theorem read_mates (hi : interval h i r) (ht : t ≠ 0) :
    mateFibre (original c h t) = mateFibre (atPhase (centered c h i) t) := by
  unfold mateFibre mating
  rw [read_lag hi ht]

end Legendre.Kary.Signed.Laurent.FourierNewton.ThreePower.Circle
