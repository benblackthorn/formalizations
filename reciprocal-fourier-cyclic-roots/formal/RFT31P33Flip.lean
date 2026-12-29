module

public import RFT31P30Banks
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.GroupWithZero.Basic

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.Roster.Fifth.SixInputs.P33

open NinthRoster Displayed P30

/-- Original false and true shores are interchanged. In each new shore
only height-zero pairs are reversed, even when its colours coincide. -/
theorem exchanged (b : Bool) (j : Fin 13) :
    let e := entry (!b) j
    (X 3).color b (early j) = (if e.2.2 = 0 then e.2.1 else e.1) ∧
    (X 3).color b (late j) = (if e.2.2 = 0 then e.1 else e.2.1) ∧
    (X 3).height b (early j) = e.2.2 ∧
    (X 3).height b (late j) = e.2.2 ∧
    (e.2.2 = 0 ∨ e.2.2 = if b then 1 else -1) := by
  cases b <;> fin_cases j <;>
    exact ⟨rfl, rfl, rfl, rfl, by first | exact Or.inl rfl | exact Or.inr rfl⟩

/-- The static pair acquires s, the dynamic pair pays s² or s·s⁻¹. -/
private theorem flip_pair (s y z t : ℂ) (p r : ℕ) (d : ℤ) (b : Bool)
    (hs : s*s = 1) (hd : d = 0 ∨ d = if b then 1 else -1) :
    y * (z ^ (if d = 0 then r else p) * t^d) +
      (s*y) * (z ^ (if d = 0 then p else r) * t^d) =
    s * (y * (z^p + s*z^r) * (s*t)^d) := by
  by_cases h : d = 0
  · subst d
    simp only [zpow_zero, mul_one, ite_true]
    calc
      _ = (s*s)*(y*z^r) + (s*y)*z^p := by rw [hs, one_mul]
      _ = _ := by ring
  have ht : s * (s*t)^d = t^d := by
    have e := hd.resolve_left h
    cases b
    · change d = -1 at e
      have hn : s ≠ 0 := by
        intro h0
        rw [h0, zero_mul] at hs
        exact zero_ne_one hs
      simp only [e, zpow_neg_one, mul_inv_rev]
      calc
        _ = (s*s⁻¹) * t⁻¹ := by ring
        _ = _ := by rw [mul_inv_cancel₀ hn, one_mul]
    · change d = 1 at e
      simp only [e, zpow_one, ← mul_assoc, hs, one_mul]
  rw [ite_eq_right h, ite_eq_right h]
  calc
    _ = y * (z^p + s*z^r) * t^d := by ring
    _ = _ := by rw [← ht]; ring

variable {z w : ℂ}

private theorem digit (hz : z ≠ 0) (a : Fin 6) (b : Bool) (i : Time) :
    z ^ sampleDigit (X 3) a b i =
      z ^ (X 3).color b i * (z ^ a.val) ^ (X 3).height b i := by
  rw [sampleDigit, zpow_add₀ hz, zpow_mul, zpow_natCast, zpow_natCast]

/-- The shifted parameter depends on this very frequency. The physical
sample on the left is still t = z^a.val at its original time addresses. -/
theorem shifted (hz : z ≠ 0) (hw : w^26 = 1) (a : Fin 6) (b : Bool) :
    (∑ j : Time, w^j.val * z ^ sampleDigit (X 3) a b j) =
      w^13 * bank (!b) z w (w^13 * z^a.val) := by
  let f (j : Time) := w^j.val * z ^ sampleDigit (X 3) a b j
  have hs : w^13 * w^13 = 1 := by rw [← pow_add]; exact hw
  calc
    _ = ∑ j : Fin (13+13), f (ZMod.finEquiv 26 j) :=
      ((ZMod.finEquiv 26).toEquiv.sum_comp f).symm
    _ = ∑ j : Fin 13, (f (early j) + f (late j)) := by
      rw [Finset.sum_add_distrib]
      exact Fin.sum_univ_add (a := 13) (b := 13) (fun i => f (ZMod.finEquiv 26 i))
    _ = _ := by
      rw [bank, Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro j _
      obtain ⟨p,r,d,e,h⟩ := exchanged b j
      dsimp only [f]
      rw [digit hz a b (early j), digit hz a b (late j), p,r,d,e,
        show (early j).val = j.val by rfl, show (late j).val = 13+j.val by rfl, pow_add]
      exact flip_pair _ _ _ _ _ _ _ b hs h

end Legendre.Kary.Signed.Laurent.FourierNewton.Roster.Fifth.SixInputs.P33
