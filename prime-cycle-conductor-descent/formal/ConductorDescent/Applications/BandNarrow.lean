module

public import ConductorDescent.Applications.RefinementDense
public import ConductorDescent.Applications.BandCode

/-!
# The two endpoint codes cannot persist

The end levels differ by two in the new alphabet. They
belong to the same parity class and split that class modulo
four. An interior site guarantees a nonempty odd mask.
-/

public section

namespace ConductorDescent.HeightFactors

open Motion Crossings

open Refinement

variable {U : Heights} {a : ℤ} {w : ℕ}

theorem missing (U : Heights) (a : ℤ) (w : ℕ) : ¬Full (ends U a w) := by
  intro h
  let x := (2 - code a w 0) % 4
  have hx : 0 ≤ x ∧ x < 4 := by unfold x; omega
  obtain ⟨i, hi⟩ := h ⟨x.toNat, by omega⟩
  change (code a w (U i) - code a w 0) % 4 = ↑x.toNat at hi
  have ht : code a w (U i) = -1 ∨ code a w (U i) = 1 ∨ code a w (U i) = 0 := by
    simp only [code]
    split_ifs <;> decide
  unfold x at hi
  omega

theorem Band.split (h : Band U a w) : ¬Unsplit 4 (ends U a w) := by
  intro hs
  obtain ⟨i, hi⟩ := h.low
  obtain ⟨j, hj⟩ := h.high
  have hw := h.pos
  have h₁ : code a w (U i) = -1 := by simp [code, hi]
  have h₂ : code a w (U j) = 1 := by simp only [hj, code]; split_ifs <;> omega
  have he := hs i j
  simp only [ends, h₁, h₂] at he
  omega

theorem Band.inner (h : Band U a w) (hf : Full U) : ∃ i, a < U i ∧ U i < a + w := by
  by_contra! hz
  have two (i) : U i = a ∨ U i = a + w := by
    have := h.limits i
    have := hz i
    omega
  obtain ⟨i, hi⟩ := hf 0
  obtain ⟨j, hj⟩ := hf 1
  obtain ⟨k, hk⟩ := hf 2
  change U i % 4 = 0 at hi
  change U j % 4 = 1 at hj
  change U k % 4 = 2 at hk
  have := two i
  have := two j
  have := two k
  omega

theorem Band.odd (h : Band U a w) (hi : ∃ i, a < U i ∧ U i < a + w) :
    ∃ i, Odd (ends U a w i) := by
  obtain ⟨i, hi⟩ := hi
  obtain ⟨j, hj⟩ := h.low
  have hz : code a w (U i) = 0 := by simp [code, hi.1.ne', hi.2.ne]
  have hl : code a w (U j) = -1 := by simp [code, hj]
  by_cases he : Odd (ends U a w i)
  · exact ⟨i, he⟩
  refine ⟨j, ?_⟩
  rw [Int.odd_iff, ends, hl]
  rw [Int.odd_iff, ends, hz] at he
  omega

end ConductorDescent.HeightFactors
