module

public import ConductorDescent.Applications.MotionReadFrame
public import ConductorDescent.Applications.OddPairs
import ConductorDescent.Applications.OddAcceptance
import ConductorDescent.Applications.MotionScale

/-!
# Localization of binary motion

Reading in new coordinates or changing the sign of every
height preserves the existence of an anchor. Thus the full
binary question also reduces to the 327 retained mask pairs.
-/

public section

namespace ConductorDescent.Motion

open OddCatalog

/-- An anchor with the two given masks and either relative sign. -/
@[expose]
def Anchored (q : ℕ) (S T : Finset (ZMod 29)) : Prop :=
  ∃ A B s, (s = 1 ∨ s = -1) ∧ Frame A B (signed S 1) (signed T s) q

variable {q : ℕ} {S T X Y : Finset (ZMod 29)}

theorem Anchored.swap (h : Anchored q S T) : Anchored q T S := by
  obtain ⟨A, B, s, hs, hf⟩ := h
  refine ⟨B, A, s, hs, ?_⟩
  rcases hs with rfl | rfl
  · exact hf.swap
  apply hf.swap.divide (by decide : (-1 : ℤ) ≠ 0)
  · intro i
    simp [signed]
  intro i
  simp [signed]

theorem Anchored.move (h : Anchored q S T) (ho : Relates S T X Y) :
    Anchored q X Y := by
  obtain ⟨a, b, c, e, ha, hc, hs, ht⟩ := ho
  obtain ⟨A, B, s, hsg, hf⟩ := h
  rcases hc with rfl | rfl
  · have he := hf.read ha b e
    rw [axis_signed ha hs, axis_signed ha ht] at he
    exact ⟨_, _, s, hsg, he⟩
  · have he := hf.reflected.read ha b e
    rw [reverse_signed ht, axis_signed ha hs, axis_signed ha rfl] at he
    exact ⟨_, _, -s, by omega, he⟩

theorem binary_iff_roster :
    Binary q ↔ ∃ r ∈ roster, Anchored q (first r) (second r) := by
  constructor
  · rintro ⟨A, B, S, T, s, ho, hs, hf⟩
    have h : Anchored q S T := ⟨_, _, s, hs, hf⟩
    obtain ⟨r, hr, he | he⟩ := covers ho
    · exact ⟨r, hr, h.move he⟩
    exact ⟨r, hr, h.swap.move he⟩
  rintro ⟨r, hr, A, B, s, hs, hf⟩
  exact ⟨A, B, _, _, s, genuine hr, hs, hf⟩

end ConductorDescent.Motion
