module

public import ConductorDescent.Interval.BlockCrossings
import ConductorDescent.Boundary.Overlaps

/-!
# Complementary crossing counts

Each right lag takes equally many sites into and out of a set. Vanishing
of the count forces a right period, impossible for a nonidentity lag
if the subset size is coprime to the order.
-/

public section

namespace ConductorDescent.Interval

open Boundary

universe u

open Finset Projection
open scoped Classical Pointwise

variable {G : Type u} [Group G] [Fintype G]

/-- Crossings out of a support, counting only one of the two directions. -/
@[expose]
noncomputable def cross (S : Finset G) (t : G) : ℕ := cuts S Sᶜ t

theorem cross_add_overlap (S : Finset G) (t : G) :
    cross S t + cuts S S t = S.card := by
  have h := outgoing_mass S t
  rw [overlap_eq] at h
  exact h

theorem cross_compl (S : Finset G) (t : G) : cross Sᶜ t = cross S t := by
  rw [cross, compl_compl]
  exact Nat.add_right_cancel ((incoming_mass S t).trans (outgoing_mass S t).symm)

theorem cross_bound (S : Finset G) (t : G) :
    cross S t ≤ min S.card (Fintype.card G - S.card) := by
  refine le_min (Nat.le_of_add_right_le (cross_add_overlap S t).le) ?_
  rw [← card_compl, ← cross_compl]
  exact Nat.le_of_add_right_le (cross_add_overlap Sᶜ t).le

theorem cross_sum (S : Finset G) :
    ∑ t, cross S t = S.card * (Fintype.card G - S.card) := by
  simpa only [card_compl, cross] using cuts_sum S Sᶜ

theorem cross_one (S : Finset G) : cross S 1 = 0 := by
  simp [cross, cuts]

private def periods (S : Finset G) : Subgroup G where
  carrier := {t | ∀ x : G, x * t ∈ S ↔ x ∈ S}
  one_mem' := by simp
  mul_mem' := by
    intro a b ha hb x
    rw [← mul_assoc, hb, ha]
  inv_mem' := by
    intro a ha x
    simpa using (ha (x * a⁻¹)).symm

omit [Fintype G] in
private theorem periods_dvd (S : Finset G) : Nat.card (periods S) ∣ S.card := by
  have eq : (S : Set G) * (periods S : Set G) = S := by
    ext x
    constructor
    · rintro ⟨y, hy, a, ha, rfl⟩
      exact (ha y).mpr hy
    · intro hx
      exact ⟨x, hx, 1, (periods S).one_mem, mul_one x⟩
  have h := (periods S).card_mul_eq_card_subgroup_mul_card_quotient (S : Set G)
  rw [eq] at h
  have card : Nat.card (S : Set G) = S.card := by
    rw [Nat.card_eq_fintype_card]
    exact Fintype.card_coe _
  rw [card] at h
  exact ⟨_, h⟩

private theorem stays {S : Finset G} {t x : G} (zero : cross S t = 0) (hx : x ∈ S) :
    x * t ∈ S := by
  by_contra out
  have h : 0 < cross S t := card_pos.mpr ⟨x, mem_filter.mpr ⟨hx, mem_compl.mpr out⟩⟩
  omega

/-- A support of size coprime to the group order has no nontrivial period. -/
theorem cross_pos {S : Finset G} (cop : S.card.Coprime (Fintype.card G))
    {t : G} (ht : t ≠ 1) : 0 < cross S t := by
  by_contra! bad
  have zero := Nat.eq_zero_of_le_zero bad
  have h : t ∈ periods S := by
    refine fun x => ⟨fun hx => ?_, stays zero⟩
    by_contra out
    have neg := stays ((cross_compl _ _).trans zero) (mem_compl.mpr out)
    exact mem_compl.mp neg hx
  have card := (periods S).card_subgroup_dvd_card
  rw [Nat.card_eq_fintype_card (α := G)] at card
  have one := Nat.eq_one_of_dvd_coprimes cop (periods_dvd S) card
  have eq : Subsingleton (periods S) := (Nat.card_eq_one_iff_unique.mp one).1
  exact ht (congrArg Subtype.val (eq.elim (⟨t, h⟩ : periods S) 1))

end ConductorDescent.Interval
