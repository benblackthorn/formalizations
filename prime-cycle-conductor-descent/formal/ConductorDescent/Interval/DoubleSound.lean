module

public import ConductorDescent.Interval.DoubleCheck
import ConductorDescent.Interval.DoubleRotate

/-!
# Soundness of the grade-five test

The traces of the second marked first moments are read
from the candidate list. Each checked table includes the
entry from the projected pair.
-/

public section

namespace ConductorDescent.Interval.Double

universe u v

open Finset Digits Triad Moment

variable {a b u v t : Data} {x : K} {i j p q : ℕ}

private theorem impossible (h : Laws a b u v t x)
    (ha : Includes i a) (hb : Includes j b) (ne : reflect u.1 ≠ 0)
    (bad : marks i j u v t x (tr b.1) = true) : False := by
  have solve : (cost u v t - t.1 * tr b.1) * (reflect u.1)⁻¹ = a.1 - b.1 := by
    apply cancel_right _ ne
    rw [h.second, add_sub_cancel_left]
  have e := mark h.marks
  simp only [marks, solve, e, sub_sub_cancel, ha.1, hb.1, Bool.not_true, Bool.false_or,
    ha.2, hb.2, decide_eq_true_eq] at bad
  exact bad h.zero

private theorem detected {ls : List K} (h : Laws a b u v t x)
    (ha : Includes i a) (hb : Includes j b) (ht : Includes q t)
    (hx : present p x = true) (hl : tr b.1 ∈ ls)
    (bad : fails i j p q ls u v = true) : False := by
  simp only [fails, ← h.linear, ht.1, Bool.not_true, Bool.false_or] at bad
  split at bad
  next z =>
    have eq := h.third
    rw [z,mul_zero,zero_add] at eq
    exact of_decide_eq_true bad eq
  next z =>
    have solve : -(v.1 * bar t.1) * (reflect (v.1 - u.1))⁻¹ = x := by
      apply cancel_right _ z
      rw [mul_comm]
      exact eq_neg_of_add_eq_zero_left h.third
    simp only [solve, hx, Bool.not_true, Bool.false_or, Bool.and_eq_true,
      decide_eq_true_eq, ht.2, Prod.mk.eta] at bad
    exact impossible h ha hb bad.1 (List.all_eq_true.mp bad.2 _ hl)

theorem contradicted {as bs us vs ts xs : List Data} {y : Data} (h : Laws a b u v t y.1)
    (ha : a ∈ as) (hb : b ∈ bs) (hu : u ∈ us) (hv : v ∈ vs) (ht : t ∈ ts)
    (hy : y ∈ xs) (bad : empty as bs us vs ts xs = true) : False := by
  simp only [empty, Bool.and_eq_true] at bad
  obtain ⟨⟨⟨⟨⟨ca,cb⟩,cv⟩,ct⟩,cx⟩, fail⟩ := bad
  let d := offset u
  have m := List.all_eq_true.mp (List.all_eq_true.mp fail _ (representative hu))
    _ (readout_mem (covered cv hv d))
  exact detected (rotate h d) (check ca ha) (check cb hb) (covered ct ht (-d))
    (covered cx hy (d+d+d)).1 (trace_mem hb) m

end ConductorDescent.Interval.Double
