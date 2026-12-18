module

public import ConductorDescent.Applications.CrossingMoments
public import ConductorDescent.Applications.MotionBits
import Mathlib.Data.Finset.Max

/-!
# The extreme levels of a height word

The span is the distance between the least and the greatest
occupied heights. At either end, the corresponding level is
nonempty and proper when the span is positive.
-/

public section

namespace ConductorDescent.HeightFactors

open Motion Crossings

/-- A nontrivial interval, with both end heights attained. -/
structure Band (U : Heights) (a : ℤ) (w : ℕ) : Prop where
  pos : 0 < w
  limits : ∀ i, a ≤ U i ∧ U i ≤ a + w
  low : ∃ i, U i = a
  high : ∃ i, U i = a + w

variable {U : Heights} {a : ℤ} {w : ℕ}

theorem exists_band (h : ¬Unsplit 4 U) : ∃ a w, Band U a w := by
  obtain ⟨i, _, hi⟩ := Finset.exists_min_image Finset.univ U Finset.univ_nonempty
  obtain ⟨j, _, hj⟩ := Finset.exists_max_image Finset.univ U Finset.univ_nonempty
  have lo (k) := hi k (Finset.mem_univ _)
  have up (k) := hj k (Finset.mem_univ _)
  have ht : U i < U j := by
    by_contra! hh
    apply h
    intro x y _
    have e : U x = U y := by
      have := lo x
      have := lo y
      have := up x
      have := up y
      omega
    rw [e]
  refine ⟨U i, (U j - U i).toNat, by omega, ?_, ⟨i, rfl⟩, ⟨j, by omega⟩⟩
  intro k
  have := up k
  exact ⟨lo k, by omega⟩

/-- Directed correlation from the highest level to the lowest. -/
@[expose]
def outer (U : Heights) (a : ℤ) (w : ℕ) : ResidueWord :=
  cross (level U (a + w)) (level U a)

theorem Band.outer_eq (h : Band U a w) (t : CyclicTime 29) :
    outer U a w t = ∑ i, if difference U t i = w then 1 else 0 := by
  rw [outer, cross]
  refine Finset.sum_congr rfl fun i _ => ?_
  have := h.limits i
  have := h.limits (i * t)
  have e : difference U t i = w ↔ U i = a + w ∧ U (i * t) = a := by
    rw [difference]
    omega
  simp only [level, e, ite_mul, one_mul, zero_mul, ite_and]

end ConductorDescent.HeightFactors
