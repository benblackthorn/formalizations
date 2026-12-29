module

public import Cyc22DigitsLabelCentralFlatJetDuoCycle
import Mathlib.Tactic.IntervalCases

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace C22Incidence.CentralFold

namespace TripleJets

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

/-- Representatives 1,2,4,8,16 for the five pairs ±d.
The sums live in the ordinary natural numbers, not mod 11. -/
@[expose] def stamp (d : F) : ℕ :=
  if d^2 = 1 then 1 else if d^2 = 4 then 2 else if d^2 = 5 then 4 else
    if d^2 = 9 then 8 else 16

theorem stamp_key (d : F) : d ≠ 0 → d = (stamp d : F) ∨ d = -(stamp d : F) := by
  have hl := ZMod.val_lt d
  rw [← ZMod.natCast_zmod_val d]
  generalize d.val = n at hl ⊢
  interval_cases n <;> decide

/-- Restriction to one of the five powers of two through sixteen. -/
abbrev Digit (i : ℕ) := i = 1 ∨ i = 2 ∨ i = 4 ∨ i = 8 ∨ i = 16

theorem stamp_digit (d : F) : Digit (stamp d) := by
  unfold stamp
  split
  · decide
  split
  · decide
  split
  · decide
  split <;> decide

theorem stamp_limit (x y : F) : 2 ≤ stamp x+stamp y ∧ stamp x+stamp y ≤ 32 := by
  have hx := stamp_digit x
  have hy := stamp_digit y
  unfold Digit at hx hy
  omega

private theorem spaced_digits {i j : ℕ} (hi : Digit i) (hj : Digit j) (hl : i < j) :
    2*i ≤ j := by
  unfold Digit at hi hj
  omega

private theorem ordered_digits {i j l r : ℕ}
    (hi : Digit i) (hj : Digit j) (hl : Digit l) (hr : Digit r)
    (h : i ≤ j) (k : l ≤ r) (hs : i+j = l+r) : i = l ∧ j = r := by
  have a := spaced_digits hj hr
  have b := spaced_digits hr hj
  have c : 0 < i := by unfold Digit at hi; omega
  have d : 0 < l := by unfold Digit at hl; omega
  omega

theorem digit_sum {i j l r : ℕ}
    (hi : Digit i) (hj : Digit j) (hl : Digit l) (hr : Digit r)
    (hs : i+j = l+r) : (i = l ∧ j = r) ∨ (i = r ∧ j = l) := by
  rcases le_total i j with ha|ha <;> rcases le_total l r with hb|hb
  · exact .inl (ordered_digits hi hj hl hr ha hb hs)
  · exact .inr (ordered_digits hi hj hr hl ha hb (hs.trans (Nat.add_comm _ _)))
  · exact .inr (ordered_digits hj hi hl hr ha hb ((Nat.add_comm _ _).trans hs)).symm
  · exact .inl (ordered_digits hj hi hr hl ha hb (by omega)).symm

private theorem stamp_square {x : F} (hx : x ≠ 0) : x^2 = (stamp x : F)^2 := by
  rcases stamp_key x hx with he|he
  · exact congrArg (· ^ 2) he
  · exact (congrArg (· ^ 2) he).trans (neg_sq _)

theorem same_stamp {x z : F} (hx : x ≠ 0) (hz : z ≠ 0) (he : stamp x = stamp z) :
    x^2 = z^2 := by rw [stamp_square hx,stamp_square hz,he]

private theorem centre_tie {x z a b : F} (hab : a ≠ b)
    (h : (x-a)^2 = (x-b)^2) (k : (z-a)^2 = (z-b)^2) : x = z := by
  apply mul_left_cancel₀ (mul_ne_zero (by decide : (2 : F) ≠ 0) (sub_ne_zero.mpr hab))
  apply sub_eq_zero.mp
  calc
    _ = ((x-b)^2-(x-a)^2) - ((z-b)^2-(z-a)^2) := by ring
    _ = 0 := by rw [h,k,sub_self,sub_self,sub_self]

theorem split_stamps {u v h k : F} {N : Keys} (m : Duo u v h k N) :
    stamp (u-h)+stamp (v-k) ≠ stamp (u-k)+stamp (v-h) := by
  intro he
  have a := sub_ne_zero.mpr m.uh
  have b := sub_ne_zero.mpr m.vk
  have c := sub_ne_zero.mpr m.uk
  have d := sub_ne_zero.mpr m.vh
  rcases digit_sum (stamp_digit _) (stamp_digit _) (stamp_digit _) (stamp_digit _) he with
    ⟨hz,hw⟩|⟨hz,hw⟩
  · exact m.uv (centre_tie m.hk (same_stamp a c hz) (same_stamp b d hw).symm)
  · apply m.hk
    have flip (x z : F) : (x-z)^2 = (z-x)^2 := by ring
    apply centre_tie m.uv
    · rw [flip h u,flip h v]
      exact same_stamp a d hz
    · rw [flip k u,flip k v]
      exact (same_stamp b c hw).symm

end TripleJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
