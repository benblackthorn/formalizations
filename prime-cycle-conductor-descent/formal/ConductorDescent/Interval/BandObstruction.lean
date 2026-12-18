module

public import ConductorDescent.Interval.BandLimit
import ConductorDescent.Interval.BandCover

/-!
# Two bins of mass forty-two and forty-nine

A nonzero native count in either bin is seven. Consequently
the two support sizes are six and seven.
-/

public section

namespace ConductorDescent.Interval.Band

universe u v

open Boundary Finset
open scoped Classical

variable {G : Type u} [Group G] [Fintype G] {π : G →* Nine.Three}
  {w : G → ℕ} {S T : Finset G} {i j : Nine.Three}

/-- Occupied lags in one quotient bin. -/
def occupied (π : G →* Nine.Three) (w : G → ℕ) (i : Nine.Three) : Finset G :=
  (univ.filter fun t => π t = i).filter fun t => 0 < w t

private theorem full (π : G →* Nine.Three)
    (low : ∀ t, cuts S T t ≤ w t) (i : Nine.Three) : Full π S T (occupied π w i) i := by
  intro x hx y hy eq
  refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, ?_⟩, lt_of_lt_of_le ?_ (low _)⟩
  · rw [map_mul, map_inv, eq, inv_mul_cancel_left]
  exact card_pos.mpr ⟨x, mem_filter.mpr ⟨hx, by simpa using hy⟩⟩

private theorem size {m : ℕ} (dvd : ∀ t, 7 ∣ w t) (high : ∀ t, π t = i → w t < 14)
    (total : (∑ t with π t = i, w t) = m * 7) : (occupied π w i).card = m := by
  have mass : (∑ t ∈ occupied π w i, w t) = (∑ t with π t = i, w t) := by
    refine sum_subset (filter_subset _ _) (fun t ht out => ?_)
    exact Nat.eq_zero_of_not_pos (fun pos => out (mem_filter.mpr ⟨ht,pos⟩))
  have eq (t) (ht : t ∈ occupied π w i) : w t = 7 := by
    obtain ⟨h,pos⟩ := mem_filter.mp ht
    have := high t (mem_filter.mp h).2
    have := dvd t
    omega
  rw [sum_congr rfl eq, sum_const, smul_eq_mul, total] at mass
  omega

theorem obstruction (n : Fintype.card G = 27) (onto : Function.Surjective π)
    (source : ∃ u, population π S u = 6) (target : ∀ v, 2 ≤ population π T v)
    (dvd : ∀ t, 7 ∣ w t) (low : ∀ t, cuts S T t ≤ w t)
    (first : (∑ t with π t = i, w t) = 42) (second : (∑ t with π t = j, w t) = 49)
    (a : ∀ t, π t = i → w t < 14) (b : ∀ t, π t = j → w t < 14)
    (forced : ∀ t, π t = j → ¬ Big π S T t → w t < 7) : False := by
  apply incompatible n onto (size (m := 6) dvd a first) (size (m := 7) dvd b second)
    source target (full π low i) (full π low j)
  intro t ht
  obtain ⟨h,pos⟩ := mem_filter.mp ht
  have att := (mem_filter.mp h).2
  exact ⟨att, of_not_not fun missed =>
    (Nat.le_of_dvd pos (dvd t)).not_gt (forced t att missed)⟩

end ConductorDescent.Interval.Band
