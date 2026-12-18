module

public import ConductorDescent.SmallNorm.MinimalColumns
import ConductorDescent.SmallNorm.OuterColumns
import ConductorDescent.Interval.Splitting
import ConductorDescent.Boundary.Slices

/-!
# The repeated-letter bound for minimal sums

Descend along a repeated prime, or a prime with a vanishing column.
The remaining squarefree case at a large prime is parallel.
-/

public section

namespace ConductorDescent.SmallNorm

open Boundary

variable {k m r : ℕ} {X : Multiset ℂ}

private theorem all_vanish (rp : r.Prime) (pos : 0 < m) (lo : 5 ≤ m.minFac)
    (lower : ∀ l, l < r * m → ∀ {Z : Multiset ℂ}, 0 < l → 5 ≤ l.minFac →
      AllLetters l Z → MinimalVanish Z → MinimalWindow Z → Cycles l Z)
    (h : MinimalVanish X) (size : MinimalWindow X) {F : Fin r → Multiset ℂ} (a : ℕ)
    (form : X = columns (root (r * m) ^ a) F) (letters : ∀ t, AllLetters m (F t))
    (zero : ∀ t, (F t).sum = 0) : Cycles (r * m) X := by
  have lt : m < r * m := by
    simpa only [one_mul] using Nat.mul_lt_mul_of_pos_right rp.one_lt pos
  have nz := (root_primitive _ (Nat.mul_pos rp.pos pos).ne').ne_zero (Nat.mul_pos rp.pos pos).ne'
  rw [form]
  apply lift_cycles rp.pos pos F
  intro i
  by_cases nil : F i = 0
  · rw [nil]
    exact Cycles.nil
  obtain ⟨sub, window⟩ := h.descend form size (pow_ne_zero a nz) i (zero i) nil
  exact lower m lt pos lo (letters i) sub window

/-- A minimal vanishing sum through weight forty splits if a letter is
repeated or if its weight is thirty-five. -/
theorem minimal_split (hk : 0 < k) (lo : 5 ≤ k.minFac) (letters : AllLetters k X)
    (h : MinimalVanish X) (size : MinimalWindow X) : Cycles k X := by
  induction k using Nat.strong_induction_on generalizing X with
  | ind k lower =>
    by_cases bound : Interval.BelowThreshold k X.card
    · exact Interval.cycles_below_threshold hk letters bound h.zero
    by_cases repeated : ∃ r m : ℕ, r.Prime ∧ k = r * m ∧ r ∣ m
    · obtain ⟨r, m, rp, rfl, dv⟩ := repeated
      have pos := (Nat.mul_pos_iff_of_pos_left rp.pos).mp hk
      have mp := Nat.minFac_prime (ne_of_gt (rp.one_lt.trans_le (Nat.le_of_dvd pos dv)))
      have low := lo.trans (Nat.minFac_le_of_dvd mp.two_le
        ((Nat.minFac_dvd m).trans (Nat.dvd_mul_left m r)))
      obtain ⟨F, form, legal, zero⟩ := split_repeated rp pos dv letters h.zero
      exact all_vanish rp pos low lower h size (F := F) 1 (by rw [pow_one]; exact form)
        legal zero
    obtain ⟨alphabet, high⟩ := threshold_factors hk lo size.1 bound
      fun p m pp eq dv => repeated ⟨p, m, pp, eq, dv⟩
    obtain ⟨r, m, rfl, rp, large, cop, hm⟩ := alphabet.step.resolve_left high
    obtain ⟨F, form, legal, same⟩ := split_coprime rp hm.pos cop letters h.zero
    by_cases van : ∃ i, (F i).sum = 0
    · obtain ⟨i, zero⟩ := van
      exact all_vanish rp hm.pos hm.least.le lower h size m form legal
        (fun t => (same t i).trans zero)
    exact parallel rp large cop hm form legal same (fun i z => van ⟨i, z⟩) h size

end ConductorDescent.SmallNorm
