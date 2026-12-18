module

public import ConductorDescent.Applications.PentagonSort

/-!
# Retention of every possible match

The minimum is nondecreasing, so the markers are constant
between equal minima. A pair with opposite keys and a nonplain
row needs the retained marker at both ends.
-/

public section

namespace ConductorDescent.Pentagon.Scan

open OddCatalog Nineteen.SignedKeys


variable {r f g : ℕ → ℕ} {k n w a b d i j : ℕ}

theorem Sorted.lt (h : Sorted r f g k n w a b d) (hij : i < j) (hj : j < w) :
    stamp r f g k n i < stamp r f g k n j := by
  induction j with
  | zero => omega
  | succ j ih =>
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hij) with hn | rfl
    · exact (ih hn (by omega)).trans (h.step _ hj)
    exact h.step _ hj

theorem Sorted.injective (h : Sorted r f g k n w a b d) (hi : i < w) (hj : j < w)
    (he : stamp r f g k n i = stamp r f g k n j) : i = j := by
  rcases lt_trichotomy i j with hn | hn | hn
  · exact ((h.lt hn hj).ne he).elim
  · exact hn
  exact ((h.lt hn hi).ne he.symm).elim

private theorem throughout (h : Sorted r f g k n w a b d) (hij : i ≤ j) (hj : j < w)
    (he : value (canon f g n) n i = value (canon f g n) n j) :
    state a b (gt f g n) i = state a b (gt f g n) j := by
  induction j with
  | zero => rw [Nat.eq_zero_of_le_zero hij]
  | succ j ih =>
    rcases Nat.eq_or_lt_of_le hij with rfl | hn
    · rfl
    have h₁ : stamp r f g k n i ≤ stamp r f g k n j := by
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hn) with hi | rfl
      · exact (h.lt hi (by omega)).le
      exact le_rfl
    have h₂ := stamp_mono (h.step j hj).le
    have hh := stamp_mono h₁
    have hs : value (canon f g n) n i = value (canon f g n) n j := by omega
    exact (ih (by omega) (by omega) hs).trans (h.same j hj (hs.symm.trans he))

theorem Sorted.kept (h : Sorted r f g k n w a b d) (hi : i < w) (hj : j < w)
    (ha : value f n i = value g n j) (hb : value g n i = value f n j)
    (hd : d.testBit i = true ∨ d.testBit j = true) :
    a.testBit i = true ∧ a.testBit j = true := by
  have hi' := hi.trans_le h.size
  have hj' := hj.trans_le h.size
  have he : value (canon f g n) n i = value (canon f g n) n j := by
    rw [minimum hi', minimum hj', ha, hb, min_comm]
  have hs : state a b (gt f g n) i = state a b (gt f g n) j := by
    rcases le_total i j with hij | hji
    · exact throughout h hij hj he
    exact (throughout h hji hi he.symm).symm
  simp only [state, Prod.mk.injEq, Nat.testBit_or] at hs
  have hp : b.testBit i = false :=
    hd.elim (h.plain i hi) (fun hx => hs.2.1.trans (h.plain j hj hx))
  rw [← hs.1, and_self]
  by_contra! hn
  have hn' := Bool.eq_false_iff.mpr hn
  have ht := h.strict i hi hn' hp
  have hv := hs.2.2
  simp only [← hs.1, ← hs.2.1, hn', hp, Bool.false_or] at hv
  have hw := Bool.eq_iff_iff.mp hv
  rw [polarity hi', polarity hj'] at hw
  omega

end ConductorDescent.Pentagon.Scan
