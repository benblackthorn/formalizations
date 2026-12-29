module

public import BHT10PrimeForce
public import BHT10PrimeBand

public section

/- The rational mixed equation has the same ordered exponent as the real one.
   The profile and common shift are both recovered, rather than postulated. -/
noncomputable section

namespace BHT10.Rational

open Fourier

/-- Rational first-row profile together with one common offset for all nonzero rows. -/
abbrev Knob (p : ℕ) := (ZMod p → ℚ) × ℚ

variable {p : ℕ} [Fact p.Prime]

/-- Include a rational block array in the corresponding real array space. -/
@[expose] def raiseSheet (A : SheetQ p) : Sheet p := fun a j => (A a j : ℝ)

theorem up (x : ℚ) : ((x : ℝ) : ℂ) = algebraMap ℚ ℂ x := by
  have h : ((x : ℝ) : ℂ) = (x : ℂ) := map_ratCast (algebraMap ℝ ℂ) x
  exact h.trans (by simp)

theorem compare (A B : SheetQ p) :
    ready A B ↔ valid (raiseSheet A) (raiseSheet B) := by
  simp only [ready, valid, weighted, delta, expo, raiseSheet, up, map_sub]

/-- Read the zero row and the change at column zero from row zero to row one. -/
@[expose] def knob (A : SheetQ p) : Knob p := (A 0, A 1 0 - A 0 0)

/-- Use the scalar offset on each nonzero row and zero on the first row. -/
def offset (v : Knob p) (a : ZMod p) : ℚ := if a = 0 then 0 else v.2

/-- Extend a rational profile to the whole block using its common offset. -/
def fill (v : Knob p) : SheetQ p := fun a j => v.1 j + offset v a

theorem knob_fill (v : Knob p) : knob (fill v) = v := by
  apply Prod.ext
  · funext j
    simp [knob, fill, offset]
  · simp [knob, fill, offset]

private theorem summation {a b : ZMod p} (h : a = 0 ∧ b ≠ 0 ∨ a ≠ 0 ∧ b = 0) :
    ∑ j, mark (expo a b j) = 0 := by
  rcases h with (⟨rfl,hb⟩ | ⟨ha,rfl⟩)
  · rw [← Equiv.sum_comp (twist (p := p) true) (fun j => mark (expo 0 b j))]
    change (∑ j : ZMod p, mark (expo 0 b j⁻¹)) = 0
    simp only [expo, inv_inv, zero_mul, zero_sub]
    trans ∑ j : ZMod p, mark (j * (-b))
    · exact Finset.sum_congr rfl fun j _ => congrArg mark (by ring)
    rw [ortho, ite_eq_right (neg_ne_zero.mpr hb)]
  · trans ∑ j : ZMod p, mark (j * a)
    · exact Finset.sum_congr rfl fun j _ => congrArg mark (by unfold expo; ring)
    rw [ortho, ite_eq_right ha]

theorem fill_ready (v : Knob p) : ready (fill v) (fill v) := by
  intro a b
  rw [weighted]
  trans (∑ j, mark (expo a b j)) * algebraMap ℚ ℂ (offset v a - offset v b)
  · rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    have e : delta (fill v) (fill v) a b j = offset v a - offset v b := by
      unfold delta fill
      ring
    rw [e]
  by_cases ha : a = 0
  · by_cases hb : b = 0
    · rw [ha, hb, sub_self, map_zero, mul_zero]
    · rw [summation (.inl ⟨ha,hb⟩), zero_mul]
  · by_cases hb : b = 0
    · rw [summation (.inr ⟨ha,hb⟩), zero_mul]
    · simp [offset, ha, hb]

theorem fill_knob (hp : 5 ≤ p) {A B : SheetQ p} (h : ready A B) :
    fill (knob A) = A ∧ fill (knob A) = B := by
  have top_row (j : ZMod p) :
      A 1 j = A 0 j + (A 1 0 - A 0 0) := by
    have e := on_top h one_ne_zero j
    rw [delta, delta, ← origin hp h j, ← origin hp h 0] at e
    calc
      _ = A 0 j + (A 1 j - A 0 j) := by ring
      _ = _ := by rw [e]
  constructor
  · funext a j
    by_cases ha : a = 0
    · simp [fill, knob, offset, ha]
    · simp only [fill, knob, offset, ite_eq_right ha]
      rw [← top_row, nonzero_rows hp h ha one_ne_zero,
        nonzero_rows hp h one_ne_zero one_ne_zero]
  · funext b j
    by_cases hb : b = 0
    · simp [fill, knob, offset, hb, origin hp h j]
    · simp only [fill, knob, offset, ite_eq_right hb]
      rw [← top_row, nonzero_rows hp h one_ne_zero hb]

end BHT10.Rational
