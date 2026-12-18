module

import ConductorDescent.NineMotion.FoldAssignments
public import ConductorDescent.NineMotion.FoldSupports
import ConductorDescent.NineMotion.FoldChecked

/-!
# From an occupied band to a folded test

For spans four through twenty-four, test the supports for
primitivity and single incidences, then use the weights and
the parity conditions to rule out the remaining cases.
-/

public section

namespace ConductorDescent.NineMotion.Fold

open Motion HeightFactors MinimalMotion Finset

variable {A B : CyclicTime 29 → ℂ} {U V : Heights} {a b : ℤ}
variable {w r s n : ℕ} {L M : List ℕ}

private theorem tested (hl : 4 ≤ w) (hh : w ≤ 24)
    {D : Finset ℤ} (hr : Address D w r s) (hx : L ∈ supports w r s)
    (hy : M ∈ supports w r s) (hf : full L = true) : reject w L M = true := by
  have hs := List.all_eq_true.mp (checked hl hh) s (List.mem_range.mpr hr.second)
  have hr' := List.all_eq_true.mp hs r (List.mem_range.mpr (Nat.lt_succ_of_le hr.first))
  have hu := List.all_eq_true.mp hr' L (List.mem_filter.mpr ⟨hx, hf⟩)
  exact List.all_eq_true.mp hu M hy

private theorem at_span (hn : ¬ShortComparison) (hf : Frame A B U V 5)
    (hu : Band U a w) (hv : Band V b w) (h : Layout L U a) (k : Layout M V b)
    {f g : ℕ → ℕ} (hx : ∀ i ∈ L, f i = weight U (a + i))
    (hy : ∀ i ∈ M, g i = weight V (b + i)) : 7 ≤ f w + f 0 + (g w + g 0) := by
  have he := charge_bound hn hf (r := w) (by have := hu.pos; omega)
    (by rw [span_start hu, span_start hv, card_singleton, card_singleton])
  rw [charge, charge, span_start hu, span_start hv, sum_singleton, sum_singleton] at he
  rw [hx _ ((h.at_level w).mpr (member.mpr hu.high)),
    hy _ ((k.at_level w).mpr (member.mpr hv.high)),
    hx _ ((h.at_level 0).mpr (by simpa using member.mpr hu.low)),
    hy _ ((k.at_level 0).mpr (by simpa using member.mpr hv.low)), Int.natCast_zero, add_zero,
    add_zero]
  exact he

private theorem accept (hn : ¬ShortComparison) (hf : Frame A B U V 5)
    (hu : Band U a w) (hv : Band V b w) (h : Layout L U a) (k : Layout M V b)
    (hp : Primitive U V) (hw : 4 ≤ w) (hb : Balanced U ∨ Balanced V) :
    reject w L M ≠ true := by
  intro he
  have hz := (hf.counts 0).marks
  simp only [reject, Bool.or_eq_true] at he
  rcases he with ((ht | hs) | hi) | he
  · have := (five_inside hn hf hu hv).2
    rw [decide_eq_true_eq, h.length, k.length] at ht
    omega
  · exact not_scaled h k hz hp hw hs
  · obtain ⟨d, _, hd⟩ := List.any_eq_true.mp hi
    rw [beq_iff_eq, h.count, k.count] at hd
    exact not_one (hf.counts 0) (by omega) hd
  obtain ⟨f, hfx, hx⟩ := h.assignments_exist hf.rows.1 hz.1
  obtain ⟨g, hgy, hy⟩ := k.assignments_exist hf.rows.2 hz.2
  have hr := List.all_eq_true.mp (List.all_eq_true.mp he f hfx) g hgy
  rw [Bool.or_eq_true, Bool.or_eq_true] at hr
  rcases hr with (hw' | hm) | hd
  · rw [decide_eq_true_eq] at hw'
    exact (at_span hn hf hu hv h k hx hy).not_gt hw'
  · rw [Bool.and_eq_true, Bool.not_eq_true', Bool.not_eq_true'] at hm
    rcases hb with hb | hb
    · exact (Bool.not_eq_true _).mpr hm.1 (h.half_of_balanced hf.rows.1 hz.1 hx hb)
    exact (Bool.not_eq_true _).mpr hm.2 (k.half_of_balanced hf.rows.2 hz.2 hy hb)
  obtain ⟨d, hd, hc⟩ := List.any_eq_true.mp hd
  rw [doubles, List.mem_filter] at hd
  obtain ⟨hd, ht⟩ := hd
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hd
  rw [beq_iff_eq, h.count, k.count] at ht
  rw [decide_eq_true_eq, h.paid_eq hx, k.paid_eq hy] at hc
  exact (charge_bound hn hf (by omega) ht).not_gt hc

theorem only_three (hn : ¬ShortComparison) (hi : n < 327) (hc : Candidate n U V)
    (hf : Frame A B U V 5) (hl : 3 ≤ w) (hh : w ≤ 24)
    (hu : Band U a w) (hv : Band V b w)
    (hx : ∃ i, a < U i ∧ U i < a + w) (hy : ∃ i, b < V i ∧ V i < b + w) :
    w = 3 := by
  by_contra he
  have hw : 4 ≤ w := by omega
  have hd := six_distances hn hf hu hv
  obtain ⟨r, s, hr⟩ := address hu.pos (mem_union_left _ (span_mem hu)) hd
  obtain ⟨L, hL, hu'⟩ := select hr hu subset_union_left hc.split.1 hx
  obtain ⟨M, hM, hv'⟩ := select hr hv subset_union_right hc.split.2 hy
  have hb := balanced_row hi hc hf
  rcases hc.full with h | h
  · exact accept hn hf hu hv hu' hv' hc.primitive hw hb
      (tested hw hh hr hL hM (hu'.full_of h))
  have hp : Primitive V U := fun d h₁ h₂ h₃ => hc.primitive d h₁ h₃ h₂
  exact accept hn hf.swap hv hu hv' hu' hp hw hb.symm
    (tested hw hh hr hM hL (hv'.full_of h))

end ConductorDescent.NineMotion.Fold
