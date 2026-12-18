module

public import ConductorDescent.NineMotion.Distances

/-!
# Folding around the midpoint

There are at most six positive distances, including the full
span. A noncentral interior level uses two more distances,
its distances from the two ends. Thus the two rows together
use at most two distinct distances to the nearer end, apart
from a possible midpoint.
-/

public section

namespace ConductorDescent.NineMotion

open Motion HeightFactors Finset

variable {U V : Heights} {A B : CyclicTime 29 → ℂ} {a b : ℤ} {w : ℕ}

private theorem numerics : ∀ i j : Fin 7, i.val + j.val ≤ 9 →
    i.val * (i.val + 12) + j.val * (j.val + 12) ≤ i.val + j.val + 24 + 120 := by decide

private theorem arithmetic {i j x y : ℕ} (hi : i < 7) (hj : j < 7) (ht : i + j ≤ 9)
    (hx : 2 * x + (i + 12) = i * (i + 12))
    (hy : 2 * y + (j + 12) = j * (j + 12)) : x + y ≤ 60 := by
  have hm : i * (i + 12) + j * (j + 12) ≤ i + j + 24 + 120 :=
    numerics ⟨i, hi⟩ ⟨j, hj⟩ ht
  omega

private theorem costs_le (hf : Frame A B U V 5) (ht : (levels U).card + (levels V).card ≤ 9)
    {D : Finset ℤ} (hu : distances (levels U) ⊆ D) (hv : distances (levels V) ⊆ D)
    (hp : ∀ r ∈ D, 0 < r) : ∑ r ∈ D, (cost U r + cost V r) ≤ 60 := by
  have hi := available hf.rows.1
  have hj := available hf.rows.2
  have hc := (hf.counts 0).marks
  rw [sum_add_distrib]
  exact arithmetic (by omega) (by omega) ht
    (cost_total hu hp (six_weights hf.rows.1 hc.1))
    (cost_total hv hp (six_weights hf.rows.2 hc.2))

theorem six_distances (hn : ¬ShortComparison) (hf : Frame A B U V 5)
    (hu : Band U a w) (hv : Band V b w) :
    (distances (levels U) ∪ distances (levels V)).card ≤ 6 := by
  let D := distances (levels U) ∪ distances (levels V)
  have hm (r) (hr : r ∈ D) := occupied (S := levels U) (T := levels V) hr
  have hl := sum_le_sum (s := D) fun r hr => cost_bound hn hf (hm r hr)
  have hh := costs_le hf (five_inside hn hf hu hv).2 (D := D)
    subset_union_left subset_union_right (fun r hr => (hm r hr).1)
  rw [sum_const, smul_eq_mul] at hl
  change D.card ≤ 6
  omega

/-- The shorter of two distinct distances to the two ends of the interval. -/
@[expose]
def radii (D : Finset ℤ) (w : ℕ) : Finset ℤ :=
  D.filter fun r => 0 < r ∧ 2 * r < w ∧ (w : ℤ) - r ∈ D

variable {D : Finset ℤ}

theorem two_radii (hw : (w : ℤ) ∈ D) (hc : D.card ≤ 6) : (radii D w).card ≤ 2 := by
  let R := radii D w
  let f (r : ℤ) := (w : ℤ) - r
  have h (r) (hr : r ∈ R) : r ∈ D ∧ 0 < r ∧ 2 * r < w ∧ f r ∈ D := mem_filter.mp hr
  have he : insert (w : ℤ) (R ∪ R.image f) ⊆ D := by
    refine insert_subset hw (union_subset (fun r hr => (h r hr).1) ?_)
    intro r hr
    obtain ⟨s, hs, rfl⟩ := mem_image.mp hr
    exact (h s hs).2.2.2
  have hs : Disjoint R (R.image f) := by
    rw [disjoint_left]
    intro r hr hi
    obtain ⟨s, hs, rfl⟩ := mem_image.mp hi
    have := (h s hs).2.2.1
    have := (h (f s) hr).2.2.1
    unfold f at *
    omega
  have ht : (w : ℤ) ∉ R ∪ R.image f := by
    intro ht
    rcases mem_union.mp ht with hi | hi
    · have := (h _ hi).2.2.1
      omega
    obtain ⟨s, hs, he⟩ := mem_image.mp hi
    have := (h s hs).2.1
    unfold f at he
    omega
  have hk := card_le_card he
  rw [card_insert_of_notMem ht, card_union_of_disjoint hs,
    card_image_of_injective _ (show Function.Injective f from fun _ _ he =>
      sub_right_inj.mp he)] at hk
  change R.card ≤ 2
  omega

theorem span_mem (hu : Band U a w) : (w : ℤ) ∈ distances (levels U) := by
  rw [mem_distances, span_start hu]
  exact ⟨by have := hu.pos; omega, singleton_nonempty _⟩

theorem cover (hu : Band U a w) (h : distances (levels U) ⊆ D)
    {d : ℤ} (hd : d ∈ inner U a w) :
    2 * (d - a) = w ∨ d - a ∈ radii D w ∨ a + w - d ∈ radii D w := by
  obtain ⟨hu', hl, hh⟩ := mem_filter.mp hd
  have hx := h (distance_of_lt (member.mpr hu.low) hu' hl)
  have hy := h (distance_of_lt hu' (member.mpr hu.high) hh)
  rcases lt_trichotomy (2 * (d - a)) (w : ℤ) with hr | hr | hr
  · exact Or.inr (Or.inl (mem_filter.mpr ⟨hx, by omega, hr, by
      rwa [show (w : ℤ) - (d - a) = a + w - d by omega]⟩))
  · exact Or.inl hr
  exact Or.inr (Or.inr (mem_filter.mpr ⟨hy, by omega, by omega, by
    rwa [show (w : ℤ) - (a + w - d) = d - a by omega]⟩))

end ConductorDescent.NineMotion
