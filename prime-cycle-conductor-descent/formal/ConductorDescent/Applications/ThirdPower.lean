module

public import ConductorDescent.Statements.CyclicPairs
import ConductorDescent.Applications.AngleSets
import ConductorDescent.Applications.FourthPower
import ConductorDescent.Applications.HighPowers
import ConductorDescent.Applications.IntegerAngles
import ConductorDescent.Applications.LowPrimitive
import ConductorDescent.Applications.PowerLabels
import ConductorDescent.Applications.SpanningResidues
import ConductorDescent.Applications.StablePowers

/-!
# Reducing both power towers to order 125

At order 625 the labels are 125th roots. Either they are all 25th
roots or a label generates the 125th roots. In the latter case the
finite lift test supplies a compatible multiplier strictly below 125.
The same lowering argument as for short angles applies.
-/

public section

namespace ConductorDescent

open AngleTests

private theorem from_third {N r b : ℕ} [NeZero N] (hc : N + 1 = r * 5) (hb : b + 1 ≤ 3)
    (hs : normalizedPairs 125 (CyclicTime N) ⊆ normalizedPairs (5 ^ b) (CyclicTime N))
    (hf : ∀ A B : CyclicTime N → ℂ, SplitPair r A B →
      (∀ z ∈ labels A ∪ labels B, z ^ 125 = 1) → ∀ ζ, IsPrimitiveRoot ζ 125 →
      ζ ∈ labels A ∪ labels B → Fits (support ζ (labels A ∪ labels B))) :
    normalizedPairs 625 (CyclicTime N) ⊆ normalizedPairs (5 ^ b) (CyclicTime N) := by
  rintro ⟨A, B⟩ hw
  have hp := split_of_normalized (r := r) (n := 3) (by simpa only [CyclicTime,
    Fintype.card_multiplicative, ZMod.card] using hc) hw
  have hh := powers_of_labels (m := 125) hw.1.1 hw.1.2.1
  have ht : IsRow 125 (jointRow A B) := by
    by_cases h : ∀ z ∈ labels A ∪ labels B, z ^ 25 = 1
    · intro x
      exact (pow_mul _ 5 25).trans (h _ (joint_label A B x))
    push Not at h
    obtain ⟨ζ, hζ, hn⟩ := h
    have he := AngleTests.primitive (a := 2) (hh _ hζ) hn
    obtain ⟨d, hd, hl, f, hu⟩ := compatible he hh (hf _ _ hp hh _ he hζ)
    have hw' : IsRow (5 ^ ((3 - b) + (b + 1))) (jointRow A B) := by
      rw [show 3 - b + (b + 1) = 4 by omega]
      exact joint_alphabet.mpr ⟨hw.1.1, hw.1.2.1⟩
    have hr := lower_by_tilt hb hs hp hw' hu.rows hd hl
    rw [show 3 - b + b = 3 by omega] at hr
    exact hr
  obtain ⟨hx, hy⟩ := joint_alphabet.mp ht
  exact hs (hp.normalized hx hy)

/-- Stabilization at length 24 only needs order 125. -/
theorem third_power_twenty_four
    (h : normalizedPairs 125 (CyclicTime 24) ⊆ normalizedPairs 5 (CyclicTime 24))
    {a : ℕ} (ha : 1 ≤ a) :
    normalizedPairs (5 ^ a) (CyclicTime 24) = normalizedPairs 5 (CyclicTime 24) := by
  refine stable_powers (r := 5) (b := 1) (by decide) (by decide : 1 + 1 ≤ 4)
    (by decide) (from_third (r := 5) (by decide) (by decide) h ?_) ha
  intro A B hp _ ζ hζ hm
  exact four_labels (one_mem hm) (fun _ => mem_bounds)
    ((support_le hζ _).trans (hp.label_bound (by decide)))

/-- Stabilization at length 29 only needs order 125. -/
theorem third_power_twenty_nine
    (h : normalizedPairs 125 (CyclicTime 29) ⊆ normalizedPairs 25 (CyclicTime 29))
    {a : ℕ} (ha : 2 ≤ a) :
    normalizedPairs (5 ^ a) (CyclicTime 29) = normalizedPairs 25 (CyclicTime 29) := by
  refine fourth_power_suffices (from_third (r := 6) (b := 2) (by decide) (by decide) h ?_) ha
  exact fun _ _ hp hh _ hζ hm => at_twenty_nine hp hh hζ hm

end ConductorDescent
