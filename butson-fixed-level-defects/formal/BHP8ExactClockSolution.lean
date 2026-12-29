module

public import BHP8ExactClockStatement

import BHP8EighthReadback
import BHP8OneClock
import BHPrintedPairEighthConformance

public section

noncomputable section
namespace BHPrintedPair.P8.ExactClock

open Butson.EightMoment

theorem level_at {q : ℕ} [NeZero q] (h : 8 ∣ q) (r : ℕ) :
    BHP3Printed.BH (attached q r) q ∧
      IsLeast (BHP3Printed.levels (attached q r)) q := by
  have bh : BHP3Printed.BH (attached q r) q := by
    rw [BHP8Eighth.Readback.same_clock q r]
    have gram := clock_gram q r
    exact ⟨gram.flat, gram.rows, clock_level h r⟩
  have low := BHP8Eighth.Readback.exact_clock h r
  refine ⟨bh, ?_⟩
  constructor
  · refine ⟨Nat.pos_of_ne_zero (NeZero.ne q), fun _ => 1, fun _ => 1,
      by simp, by simp, ?_⟩
    have same : Matrix.of (fun i j => (1 : ℂ) * attached q r i j * 1) =
        attached q r := by
      apply Matrix.ext
      intro i j
      change (1 : ℂ) * attached q r i j * 1 = attached q r i j
      rw [one_mul, mul_one]
    rw [same]
    exact bh
  · intro k hk
    obtain ⟨pos, u, v, hu, hv, phased⟩ := hk
    exact low.2 ⟨pos, u, v, hu, hv, phased.2.2⟩

theorem all_levels : levelsWith id := by
  intro q inst h r
  exact (level_at h r).2

theorem full_claim : eighthRootTower ∧ levelsWith id :=
  ⟨BHPrintedPair.P8.Solution.answer, all_levels⟩

theorem answer : claim := full_claim

theorem witness_eight_height_zero :
    BHP3Printed.BH (attached 8 0) 8 ∧
      IsLeast (BHP3Printed.levels (attached 8 0)) 8 :=
  level_at (q := 8) (by decide) 0

open Filter
open scoped Real Topology

/-- Direct instances of both closed proof roots on the same physical clock. -/
theorem protected_level_instances :
    withClock 8 ∧ BHP3Printed.BH (attached 8 0) 8 ∧
    IsLeast (BHP3Printed.levels (attached 8 0)) 8 ∧
    ∃ r : ℕ, 0 < r ∧
      0 < fullRank Complex.ofRealHom (power r) ∧
      0 < firstRank Complex.ofRealHom (power r) (fun _ => 0) ∧
      0 < fullRank Complex.ofRealHom (attached 8 r) ∧
      0 < firstRank Complex.ofRealHom (attached 8 r) ((fun _ => 0),0) := by
  have h := full_claim
  have hc : withClock 8 := h.1.2.2 8 (by decide)
  have bh := witness_eight_height_zero.1
  have least : IsLeast (BHP3Printed.levels (attached 8 0)) 8 :=
    answer.2 8 (by decide) 0
  refine ⟨hc,bh,least,?_⟩
  obtain ⟨a,ha⟩ := eventually_atTop.mp h.1.2.1.1.1
  obtain ⟨i,hi⟩ := eventually_atTop.mp h.1.2.1.2.1
  obtain ⟨j,hj⟩ := eventually_atTop.mp hc.1.1
  obtain ⟨k,hk⟩ := eventually_atTop.mp hc.2.1
  let r := max 1 (max a (max i (max j k)))
  have g : max a (max i (max j k)) ≤ r := le_max_right _ _
  have ge : max i (max j k) ≤ r := (le_max_right _ _).trans g
  have g' : max j k ≤ r := (le_max_right _ _).trans ge
  exact ⟨r, lt_of_lt_of_le (by decide : 0 < 1) (le_max_left _ _),
    ha r ((le_max_left _ _).trans g),
    hi r ((le_max_left _ _).trans ge),
    hj r ((le_max_left _ _).trans g'),hk r ((le_max_right _ _).trans g')⟩


end BHPrintedPair.P8.ExactClock
end
