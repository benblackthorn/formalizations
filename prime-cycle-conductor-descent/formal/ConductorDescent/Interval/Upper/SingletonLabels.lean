module

public import ConductorDescent.Interval.Upper.CommonTag
import ConductorDescent.SmallNorm.OutsideLabels

/-!
# The singleton cannot support an outside label
-/

public section

namespace ConductorDescent.Interval.Upper

open Boundary Further.Range

universe u

variable {k p r q h j : ℕ} {G : Type u} [Fintype G] {A B : G → ℂ}
  {X Y : Multiset ℂ}

open Finset
open scoped Classical

variable {z : ℂ}
  {w : Triple k A} {v : Triple k B}

theorem many_equal (h : LengthCycles k (fun i => i = 11 ∨ i = 13) X) (z : ℂ) :
    powerCount 143 z X = 0 ∨ 11 ≤ powerCount 143 z X := by
  induction h with
  | nil => exact .inl (by simp [powerCount])
  | cons i a ip _ _ ok _ ih =>
    have dv : i ∣ 143 := by rcases ok with rfl | rfl <;> decide
    have c := SmallNorm.count_collapsed ip dv a z
    rw [powerCount_add]
    omega

variable [Group G]

theorem few_outside (hk : k ≠ 0) (row : IsRow k A) (two : w.TwoPrimes) (h : w.Aligned)
    (ne : z ≠ 1) (t : G) : powerCount 143 z (products t A) ≤ 2 := by
  obtain ⟨u⟩ := locate w
  rw [Located.count]
  refine le_trans (card_le_card ?_) (u.two_exceptions t)
  intro x hx
  by_contra ex
  obtain ⟨i, j, l, r⟩ := u.ordinary ex
  have eq := (u.direction hk row two l r).symm.trans (mem_filter.mp hx).2
  rw [h i j, div_self (w.tag_ne hk j)] at eq
  exact ne eq.symm

theorem no_outside (hk : k ≠ 0) (pair : (A, B) ∈ legendrePairs k G)
    (first : w.TwoPrimes) (last : v.TwoPrimes) (a : w.Aligned) (c : v.Aligned)
    (h : Counts k j A B) (ne : z ≠ 1) (t : G) (nt : t ≠ 1) :
    powerCount 143 z (products t A) = 0 := by
  have size := many_equal (h.both t nt) z
  rw [Time.corrected_power, ite_eq_right ne.symm] at size
  have := few_outside (A := A) hk pair.1 first a ne t
  have := few_outside (A := B) hk pair.2.1 last c ne t
  omega

theorem confined (hk : k ≠ 0) (pair : (A, B) ∈ legendrePairs k G)
    (first : w.TwoPrimes) (last : v.TwoPrimes) (a : w.Aligned) (c : v.Aligned)
    (h : Counts k j A B) : IsRow 143 A := by
  intro x
  change A x ^ 143 = 1
  rcases w.layout with ⟨neg, _⟩ | ⟨_, _, _, eq⟩
  · obtain ⟨u⟩ := locate w
    rcases u.covers x with ex | ⟨i, hi⟩
    · have mem : A x ∈ w.remainder := by rw [← u.outside]; exact Multiset.mem_map.mpr ⟨x, ex, rfl⟩
      simp [Triple.remainder, neg] at mem
    exact (u.value first hi).trans ((a i 0).trans (Triple.pinned first neg))
  have one : (1 : ℂ) ∈ rowBag A := by
    rw [eq]
    exact Multiset.mem_add.mpr (.inl (Multiset.mem_singleton_self _))
  obtain ⟨y, _, hy⟩ := Multiset.mem_map.mp one
  by_contra ne
  have nt : x⁻¹ * y ≠ 1 := fun e => ne (by rw [inv_mul_eq_one.mp e, hy, one_pow])
  apply Multiset.count_eq_zero.mp (no_outside hk pair first last a c h ne _ nt)
  refine Multiset.mem_map.mpr ⟨_, Multiset.mem_map.mpr ⟨x, mem_univ_val x, rfl⟩, ?_⟩
  rw [mul_inv_cancel_left, hy, star_one, mul_one]

end ConductorDescent.Interval.Upper
