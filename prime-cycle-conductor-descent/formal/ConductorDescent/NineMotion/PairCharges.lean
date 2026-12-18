module

public import ConductorDescent.NineMotion.HeightColumns
public import ConductorDescent.NineMotion.LevelWeights
public import ConductorDescent.NineMotion.TwoProducts
import ConductorDescent.Applications.CoverSymmetry

/-!
# The weight in a displacement

The sum of the four weights is counted with repetition if the
two products share a level. The products can occur on either row.
-/

public section

namespace ConductorDescent.NineMotion

open Motion Crossings HeightFactors Finset

/-- The weight paid by one row in a displacement. -/
@[expose]
def charge (U : Heights) (r : ℤ) : ℕ :=
  ∑ d ∈ starts (levels U) r, (weight U (d + r) + weight U d)

variable {U V : Heights} {A B : CyclicTime 29 → ℂ} {r d e : ℤ}

theorem level_size (h : Partition 6 (completedRow A) (completed U)) (hd : d ∈ levels U) :
    Size (weight U d) (sites U d).card := by
  refine ⟨weight_pos h hd, ?_, ?_⟩ <;> rw [five_weight h] <;> split <;> omega

theorem product_size (h : Partition 6 (completedRow A) (completed U))
    (hr : 0 < r) (hd : d ∈ starts (levels U) r) :
    ProductSize (sites U (d + r)) (sites U d) (weight U (d + r)) (weight U d) := by
  obtain ⟨hx, hy⟩ := mem_starts.mp hd
  refine ⟨level_size h hy, level_size h hx, ?_, ?_⟩
  · rw [five_weight h, five_weight h]
    split_ifs <;> omega
  rw [disjoint_left]
  intro i hi hj
  have he := (mem_filter.mp hi).2.symm.trans (mem_filter.mp hj).2
  omega

private theorem record (U : Heights) (r d : ℤ) (t : ZMod 29) :
    term U r d (Multiplicative.ofAdd (-t)) =
      (differenceCount (sites U (d + r)) (sites U d) t : ZMod 5) := by
  rw [term, cross, ← Multiplicative.ofAdd.sum_comp, ThinProducts.column_count]
  simp only [sites, filter_filter, mem_filter, mem_univ, true_and, card_filter,
    Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero, level,
    ← ofAdd_add, sub_eq_add_neg, ite_mul, one_mul, zero_mul, ite_and]

private theorem pair_charge (hn : ¬ShortComparison)
    (ha : Partition 6 (completedRow A) (completed U))
    (hb : Partition 6 (completedRow B) (completed V))
    (hr : 0 < r) (hd : d ∈ starts (levels U) r) (he : e ∈ starts (levels V) r)
    (ht : ∀ t, term U r d t + term V r e t = 0) :
    7 ≤ weight U (d + r) + weight U d + (weight V (e + r) + weight V e) := by
  apply seven hn (product_size ha hr hd) (product_size hb hr he)
  intro t
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  rw [Nat.cast_add, ← record, ← record]
  exact ht _

private theorem single_row (hn : ¬ShortComparison)
    (ha : Partition 6 (completedRow A) (completed U))
    (hr : 0 < r) (hu : (starts (levels U) r).card = 2)
    (ht : ∀ t, (∑ d ∈ starts (levels U) r, term U r d t) = 0) :
    7 ≤ charge U r := by
  obtain ⟨a, b, hab, he⟩ := card_eq_two.mp hu
  have hs : a ∉ ({b} : Finset ℤ) := by simpa only [mem_singleton] using hab
  rw [charge, he, sum_insert hs, sum_singleton]
  apply pair_charge hn ha ha hr (by rw [he]; simp) (by rw [he]; simp)
  simpa only [he, sum_insert hs, sum_singleton] using ht

theorem charge_bound (hn : ¬ShortComparison) (hf : Frame A B U V 5)
    (hr : 0 < r) (ht : (starts (levels U) r).card + (starts (levels V) r).card = 2) :
    7 ≤ charge U r + charge V r := by
  have hc := columns (hf.counts 0) hr
  by_cases hu : (starts (levels U) r).card = 0
  · have he := card_eq_zero.mp hu
    have hv : (starts (levels V) r).card = 2 := by omega
    apply le_add_left
    apply single_row hn hf.rows.2 hr hv
    simpa only [he, sum_empty, zero_add] using hc
  by_cases hv : (starts (levels V) r).card = 0
  · have he := card_eq_zero.mp hv
    have hs : (starts (levels U) r).card = 2 := by omega
    apply le_add_right
    apply single_row hn hf.rows.1 hr hs
    simpa only [he, sum_empty, add_zero] using hc
  obtain ⟨a, ha⟩ := card_eq_one.mp (show (starts (levels U) r).card = 1 by omega)
  obtain ⟨b, hb⟩ := card_eq_one.mp (show (starts (levels V) r).card = 1 by omega)
  rw [charge, charge, ha, hb, sum_singleton, sum_singleton]
  apply pair_charge hn hf.rows.1 hf.rows.2 hr (by rw [ha]; simp) (by rw [hb]; simp)
  simpa only [ha, hb, sum_singleton] using hc

end ConductorDescent.NineMotion
