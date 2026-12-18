module

public import ConductorDescent.NineMotion.PairCharges

/-!
# At most five interior pentagons

At the common span only the two products between the endpoints
contribute. In the absence of a short comparison, the ends use
at least seven pentagons. At most five remain in the two
open intervals combined.
-/

public section

namespace ConductorDescent.NineMotion

open Motion HeightFactors Finset

/-- The levels strictly between the endpoints of the interval. -/
@[expose]
def inner (U : Heights) (a : ℤ) (w : ℕ) : Finset ℤ :=
  (levels U).filter fun d => a < d ∧ d < a + w

/-- Weight of the open interval. -/
@[expose]
def inside (U : Heights) (a : ℤ) (w : ℕ) : ℕ :=
  ∑ d ∈ inner U a w, weight U d

variable {U V : Heights} {A B : CyclicTime 29 → ℂ} {a b : ℤ} {w : ℕ}

theorem span_start (hu : Band U a w) : starts (levels U) w = {a} := by
  ext d
  rw [mem_starts, mem_singleton]
  constructor
  · intro h
    obtain ⟨i, hi⟩ := member.mp h.1
    obtain ⟨j, hj⟩ := member.mp h.2
    have := hu.limits i
    have := hu.limits j
    omega
  rintro rfl
  exact ⟨member.mpr hu.low, member.mpr hu.high⟩

private theorem split (hu : Band U a w) :
    levels U = insert (a + w) (insert a (inner U a w)) := by
  ext d
  simp only [mem_insert, inner, mem_filter]
  constructor
  · intro hd
    obtain ⟨i, hi⟩ := member.mp hd
    have := hu.limits i
    exact or_iff_not_imp_left.mpr fun _ => or_iff_not_imp_left.mpr fun _ => ⟨hd, by omega⟩
  rintro (rfl | rfl | h)
  · exact member.mpr hu.high
  · exact member.mpr hu.low
  exact h.1

private theorem above (hu : Band U a w) : a + w ∉ insert a (inner U a w) := by
  simp only [mem_insert, inner, mem_filter]
  have := hu.pos
  omega

private theorem below (U : Heights) (a : ℤ) (w : ℕ) : a ∉ inner U a w := by
  simp [inner]

theorem interior_bound (h : Partition 6 (completedRow A) (completed U))
    (hz : ∃ i, U i = 0) (hu : Band U a w) :
    charge U w + inside U a w = 6 ∧ (levels U).card ≤ 2 + inside U a w := by
  constructor
  · have he := six_weights h hz
    rw [split hu, sum_insert (above hu), sum_insert (below _ _ _)] at he
    rw [charge, span_start hu, sum_singleton, inside, add_assoc]
    exact he
  have hl : (inner U a w).card ≤ inside U a w := by
    simpa only [inside, sum_const, smul_eq_mul, mul_one] using
      (sum_le_sum (s := inner U a w) (f := fun _ => 1) (g := weight U)
        fun _ hd => weight_pos h (mem_filter.mp hd).1)
  rw [split hu, card_insert_of_notMem (above hu), card_insert_of_notMem (below _ _ _)]
  omega

theorem five_inside (hn : ¬ShortComparison) (hf : Frame A B U V 5)
    (hu : Band U a w) (hv : Band V b w) :
    inside U a w + inside V b w ≤ 5 ∧ (levels U).card + (levels V).card ≤ 9 := by
  have hc := (hf.counts 0).marks
  obtain ⟨hx, hy⟩ := interior_bound hf.rows.1 hc.1 hu
  obtain ⟨hz, ht⟩ := interior_bound hf.rows.2 hc.2 hv
  have hk := charge_bound hn hf (r := w) (by have := hu.pos; omega)
    (by rw [span_start hu, span_start hv, card_singleton, card_singleton])
  omega

end ConductorDescent.NineMotion
