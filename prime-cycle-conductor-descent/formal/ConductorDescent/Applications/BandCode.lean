module

public import ConductorDescent.Applications.CrossingMoments
public import ConductorDescent.Applications.BandBase

/-!
# Recoding just the two end levels

Give the endpoints opposite signs and the interior zero.
Subtract the code of zero, so the added site remains stationary.
-/

public section

namespace ConductorDescent.HeightFactors

open Motion Crossings

/-- Signed code before recentering. -/
@[expose]
def code (a : ℤ) (w : ℕ) (x : ℤ) : ℤ :=
  if x = a then -1 else if x = a + w then 1 else 0

/-- An integer word centred at the code of height zero. -/
@[expose]
def ends (U : Heights) (a : ℤ) (w : ℕ) : Heights :=
  fun i => code a w (U i) - code a w 0

/-- Number of edges having both ends at the lower level or both at the upper level. -/
@[expose]
def sameEnd (U : Heights) (a : ℤ) (w : ℕ) : ResidueWord :=
  cross (level U a) (level U a) + cross (level U (a + w)) (level U (a + w))

/-- Count of the recoded displacements of size one. -/
@[expose]
def nextEnd (U : Heights) (a : ℤ) (w : ℕ) (t : CyclicTime 29) : ZMod 5 :=
  ∑ i, if difference (ends U a w) t i = 1 then 1 else 0

variable {U : Heights} {a : ℤ} {w : ℕ}

theorem ends_counts (hc : RowCounts U) (a : ℤ) (w : ℕ) : RowCounts (ends U a w) := by
  intro f hf
  simpa only [Int.emod_zero, ends] using
    hc (fun x => f (code a w x - code a w 0)) (by rwa [sub_self])

theorem Band.next_eq (h : Band U a w) (t : CyclicTime 29) :
    nextEnd U a w t = sameEnd U a w 1 - sameEnd U a w t - 2 * outer U a w t := by
  have hh := Equiv.sum_comp (Equiv.mulRight t) (fun i => level U a i * level U a i)
  simp only [Equiv.coe_mulRight] at hh
  simp only [nextEnd, sameEnd, Pi.add_apply, outer, cross, mul_one]
  rw [← hh]
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hw := h.pos
  simp only [difference, ends, code, level, sub_sub_sub_cancel_right]
  split_ifs <;> first | omega | decide

end ConductorDescent.HeightFactors
