module

public import ConductorDescent.NineMotion.EndsWeights

/-!
# Counting the positive distances

Give a pair of levels of weights p and q the cost 1+p+q.
Three pairs already cost nine. Two pairs have the same lower
bound unless there is a short comparison. Summing all costs
on a row of k levels counts each weight k−1 times.
-/

public section

namespace ConductorDescent.NineMotion

open Motion HeightFactors Finset

/-- The positive distances realized by a finite set of levels. -/
def distances (S : Finset ℤ) : Finset ℤ :=
  ((S ×ˢ S).image fun p => p.2 - p.1).filter fun r => 0 < r

/-- Total cost paid by one row at one distance. -/
@[expose]
def cost (U : Heights) (r : ℤ) : ℕ :=
  (starts (levels U) r).card + charge U r

variable {U V : Heights} {A B : CyclicTime 29 → ℂ} {r : ℤ}
variable {S D : Finset ℤ}

theorem mem_distances : r ∈ distances S ↔ 0 < r ∧ (starts S r).Nonempty := by
  rw [distances, mem_filter]
  constructor
  · rintro ⟨he, hr⟩
    obtain ⟨⟨a, b⟩, h, rfl⟩ := mem_image.mp he
    exact ⟨hr, a, mem_starts.mpr ⟨(mem_product.mp h).1, by
      rw [add_sub_cancel]; exact (mem_product.mp h).2⟩⟩
  rintro ⟨hr, a, ha⟩
  exact ⟨mem_image.mpr ⟨(a, a + r), mem_product.mpr (mem_starts.mp ha),
    add_sub_cancel_left _ _⟩, hr⟩

theorem distance_of_lt {a b : ℤ} (ha : a ∈ S) (hb : b ∈ S) (h : a < b) :
    b - a ∈ distances S :=
  mem_filter.mpr ⟨mem_image.mpr ⟨(a, b), mem_product.mpr ⟨ha, hb⟩, rfl⟩, by omega⟩

private theorem minimum (h : Partition 6 (completedRow A) (completed U)) (r : ℤ) :
    2 * (starts (levels U) r).card ≤ charge U r := by
  have he (d) (hd : d ∈ starts (levels U) r) : 2 ≤ weight U (d + r) + weight U d :=
    Nat.add_le_add (weight_pos h (mem_starts.mp hd).2) (weight_pos h (mem_starts.mp hd).1)
  have hs := sum_le_sum he
  rw [sum_const, smul_eq_mul, mul_comm] at hs
  exact hs

theorem occupied {T : Finset ℤ} (hr : r ∈ distances S ∪ distances T) :
    0 < r ∧ 0 < (starts S r).card + (starts T r).card := by
  rw [mem_union, mem_distances, mem_distances, ← card_pos, ← card_pos] at hr
  omega

theorem cost_bound (hn : ¬ShortComparison) (hf : Frame A B U V 5)
    (ht : 0 < r ∧ 0 < (starts (levels U) r).card + (starts (levels V) r).card) :
    9 ≤ cost U r + cost V r := by
  have hx := not_one (hf.counts 0) ht.1
  have hy := charge_bound hn hf ht.1
  have := minimum hf.rows.1 r
  have := minimum hf.rows.2 r
  unfold cost
  by_cases he : (starts (levels U) r).card + (starts (levels V) r).card = 2
  · have := hy he
    omega
  omega

private def fee (U : Heights) (a b : ℤ) : ℕ := 1 + (weight U b + weight U a)

private theorem fee_sum (h : distances S ⊆ D) (hp : ∀ r ∈ D, 0 < r)
    {a : ℤ} (ha : a ∈ S) :
    (∑ r ∈ D with a + r ∈ S, fee U a (a + r)) =
      ∑ b ∈ S with a < b, fee U a b := by
  apply sum_bij' (fun r _ => a + r) (fun b _ => b - a)
  · intro r hr
    obtain ⟨hr, he⟩ := mem_filter.mp hr
    exact mem_filter.mpr ⟨he, by have := hp r hr; omega⟩
  · intro b hb
    obtain ⟨hb, he⟩ := mem_filter.mp hb
    exact mem_filter.mpr ⟨h (distance_of_lt ha hb he), by rwa [add_sub_cancel]⟩
  · exact fun _ _ => add_sub_cancel_left _ _
  · exact fun _ _ => add_sub_cancel _ _
  exact fun _ _ => rfl

private theorem oriented (h : distances (levels U) ⊆ D) (hp : ∀ r ∈ D, 0 < r) :
    ∑ r ∈ D, cost U r =
      ∑ a ∈ levels U, ∑ b ∈ levels U, if a < b then fee U a b else 0 := by
  have hx (r : ℤ) : cost U r =
      ∑ a ∈ levels U, if a + r ∈ levels U then fee U a (a + r) else 0 := by
    rw [← sum_filter, cost, charge, starts]
    simp only [fee, sum_add_distrib, sum_const, smul_eq_mul, mul_one]
  simp_rw [hx]
  rw [sum_comm]
  refine sum_congr rfl fun a ha => ?_
  rw [← sum_filter, ← sum_filter, fee_sum h hp ha]

theorem cost_total (h : distances (levels U) ⊆ D) (hp : ∀ r ∈ D, 0 < r)
    (hs : ∑ d ∈ levels U, weight U d = 6) :
    2 * ∑ r ∈ D, cost U r + ((levels U).card + 12) =
      (levels U).card * ((levels U).card + 12) := by
  have he (a b : ℤ) :
      (if a < b then fee U a b else 0) + (if b < a then fee U b a else 0) +
        (if b = a then fee U a b else 0) = fee U a b := by
    unfold fee
    split_ifs <;> omega
  have hd : (∑ a ∈ levels U, ∑ b ∈ levels U, if b = a then fee U a b else 0) =
      (levels U).card + 12 := by
    have hr (a : ℤ) (ha : a ∈ levels U) :
        (∑ b ∈ levels U, if b = a then fee U a b else 0) = fee U a a := by
      rw [sum_ite_eq', ite_eq_left ha]
    rw [sum_congr rfl hr]
    simp only [fee, sum_add_distrib, hs, sum_const, smul_eq_mul, mul_one]
  have hf : (∑ a ∈ levels U, ∑ b ∈ levels U, fee U a b) =
      (levels U).card * ((levels U).card + 12) := by
    simp only [fee, sum_add_distrib, hs, sum_const, smul_eq_mul, mul_one, ← mul_sum]
    ring
  have hh := sum_congr (s₁ := levels U) rfl fun a _ =>
    sum_congr (s₁ := levels U) rfl fun b _ => he a b
  rw [hf] at hh
  simp only [sum_add_distrib] at hh
  rw [hd] at hh
  rw [oriented h hp, two_mul]
  conv_lhs => lhs; rhs; rw [sum_comm]
  exact hh

end ConductorDescent.NineMotion
