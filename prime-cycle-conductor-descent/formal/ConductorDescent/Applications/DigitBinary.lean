module

public import ConductorDescent.Applications.DigitConclusion
import ConductorDescent.Applications.MotionShift
import ConductorDescent.Applications.EqualConductors

/-!
# No binary motion through a five-primary anchor

After fixing one letter on the first moving mask, take the
actual common conductor of the rows. Its least significant
digits would give a nonzero solution of a checked system.
The exponent of the starting alphabet is arbitrary.
-/

public section

namespace ConductorDescent.DigitCheck

open Motion OddCatalog

private theorem pivot_gauge {S T : Finset (ZMod 29)} {s : ℤ}
    {A B : CyclicTime 29 → ℂ} {a : ℕ}
    (h : Frame A B (signed S 1) (signed T s) (5 ^ a)) (i : ZMod 29) (hi : i ∈ S) :
    ∃ n C D, Gauge S T s i n C D := by
  let j := Multiplicative.ofAdd i
  have ha : A j ^ (5 ^ a) = 1 := h.first j
  have hn : A j ≠ 0 := by
    intro he
    rw [he, zero_pow (by positivity : 5 ^ a ≠ 0)] at ha
    exact zero_ne_one ha
  have hp : (A j)⁻¹ ^ (5 ^ a) = 1 := by rw [inv_pow, ha, inv_one]
  have hg := (h.family (by positivity)).shift (by positivity) hp
  have he : vary A (signed S 1) (A j)⁻¹ j = 1 := by
    have hs : signed S 1 j = 1 := ite_eq_left hi
    rw [vary, hs, zpow_one, mul_inv_cancel₀ hn]
  obtain ⟨b, hb, _, hc, hd, hm⟩ := common_power_at_twenty_nine hg.normalized
  obtain ⟨n, rfl⟩ : ∃ n, b = n + 1 := ⟨b - 1, by omega⟩
  have hf := hg.frame (by positivity)
  exact ⟨n, _, _, ⟨hm.1.1, hm.1.2.1, hf.rows, hf.lags⟩, he, hc, hd⟩

private theorem encode {s : ℤ} (hs : s = 1 ∨ s = -1) (a b : Bool) :
    ∃ c : Fin 8, relative c.val = s ∧ direction c.val false = a ∧ direction c.val true = b := by
  rcases hs with rfl | rfl <;> cases a <;> cases b <;> decide

theorem no_candidate {s : ℤ} {n : ℕ} (hn : n < 327) (hs : s = 1 ∨ s = -1)
    (u v : ResidueWord) : ¬Candidate (leftMask n) (rightMask n) s (anchor n) u v := by
  intro h
  obtain ⟨x, hx⟩ := h.projections false
  obtain ⟨y, hy⟩ := h.projections true
  obtain ⟨c, rfl, rfl, rfl⟩ := encode hs x y
  have he : Solution n c.val u v := by
    refine ⟨h.pivot, h.linear, h.quadratic, ?_⟩
    rintro (_ | _)
    · exact hx
    exact hy
  obtain ⟨rfl, rfl⟩ := all_systems n hn c.val c.isLt u v he
  rcases h.nonzero with ⟨i, hi⟩ | ⟨i, hi⟩ <;> exact hi rfl

theorem no_binary (a : ℕ) : ¬ Binary (5 ^ a) := by
  rw [binary_iff_roster]
  rintro ⟨r, hr, A, B, s, hs, hf⟩
  obtain ⟨n, hn, rfl⟩ := reaches hr
  obtain ⟨_, _, _, hg⟩ := pivot_gauge hf _ (anchor_site hn).2
  obtain ⟨u, v, hu⟩ := hg.digits
  apply no_candidate hn hs u v
  rw [(physical hn).1, (physical hn).2]
  exact hu.candidate

end ConductorDescent.DigitCheck
