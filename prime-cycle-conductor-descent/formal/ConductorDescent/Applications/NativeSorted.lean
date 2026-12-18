module

public import ConductorDescent.Applications.NativeChecks

/-!
# From adjacent comparisons to exclusion of opposite keys

All entries with the same minimum occur consecutively. Their signs
then agree by the adjacent test. Exchanging forward and opposite
versions would reverse the sign unless there was a tie.
-/

public section

namespace ConductorDescent.Nineteen.SignedKeys

open OddCatalog

variable {r f g : ℕ → ℕ} {i j n k w : ℕ}

theorem Ordered.strict (h : Ordered r f g k n w) (hij : i < j) (hj : j < w) :
    stamp r f g k n i < stamp r f g k n j := by
  induction j with
  | zero => omega
  | succ j ih =>
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hij) with hn | rfl
    · exact (ih hn (by omega)).trans (h.1 _ hj)
    exact h.1 _ hj

theorem Ordered.injective (h : Ordered r f g k n w) (hi : i < w) (hj : j < w)
    (he : stamp r f g k n i = stamp r f g k n j) : i = j := by
  rcases lt_trichotomy i j with hn | hn | hn
  · exact ((h.strict hn hj).ne he).elim
  · exact hn
  exact ((h.strict hn hi).ne he.symm).elim

private theorem constant_sign (h : Ordered r f g k n w) (hij : i ≤ j) (hj : j < w)
    (he : value (canon f g n) n i = value (canon f g n) n j) :
    (gt f g n).testBit i = (gt f g n).testBit j := by
  induction j with
  | zero => rw [Nat.eq_zero_of_le_zero hij]
  | succ j ih =>
    rcases Nat.eq_or_lt_of_le hij with rfl | hn
    · rfl
    have h₁ : stamp r f g k n i ≤ stamp r f g k n j := by
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hn) with hi | rfl
      · exact (h.strict hi (by omega)).le
      exact le_rfl
    have h₂ := stamp_mono (h.1 j hj).le
    have hh := stamp_mono h₁
    have hs : value (canon f g n) n i = value (canon f g n) n j := by omega
    exact (ih (by omega) (by omega) hs).trans (h.2 j hj (hs.symm.trans he))

theorem Ordered.opposite (h : Ordered r f g k n w) (hw : w ≤ width) (hi : i < w) (hj : j < w)
    (ha : value f n i = value g n j) (hb : value g n i = value f n j) :
    value f n i = value g n i := by
  have hi' := hi.trans_le hw
  have hj' := hj.trans_le hw
  have he : value (canon f g n) n i = value (canon f g n) n j := by
    rw [minimum hi', minimum hj', ha, hb, min_comm]
  have hs : (gt f g n).testBit i = (gt f g n).testBit j := by
    rcases le_total i j with hh | hh
    · exact constant_sign h hh hj he
    exact (constant_sign h hh hi he.symm).symm
  have ht := Bool.eq_iff_iff.mp hs
  rw [polarity hi', polarity hj'] at ht
  omega

end ConductorDescent.Nineteen.SignedKeys
