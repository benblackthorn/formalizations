module

public import Mathlib.GroupTheory.Coset.Card
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Card

/-!
# Overlaps of a four- or five-element set in a group of order ten

Suppose every nonidentity shift has overlap zero or four. For a
four-element set, the difference of any two elements is a period,
so the set is a coset. For a five-element set, summing the overlaps
forces two distinct shifts to give translates disjoint from the
original set. Both translates equal its complement, giving a period.
-/

public section

namespace ConductorDescent.SmallNorm.Time.Ten

open Finset

universe u

variable {G : Type u} [Group G] [Fintype G] [DecidableEq G] {S : Finset G}

/-- Ordered internal edges of S at one shift. -/
@[expose]
def overlap (S : Finset G) (t : G) : ℕ := (S.filter fun x => x * t ∈ S).card

private theorem four (size : Fintype.card G = 10) (small : S.card = 4)
    (counts : ∀ t, t ≠ 1 → overlap S t = 0 ∨ overlap S t = 4) : False := by
  let H : Subgroup G :=
    { carrier := {t | ∀ x, x ∈ S ↔ x * t ∈ S}
      one_mem' := by simp
      mul_mem' := fun {a b} ha hb x => by rw [← mul_assoc]; exact (ha x).trans (hb _)
      inv_mem' := fun {a} ha x => by simpa using (ha (x * a⁻¹)).symm }
  obtain ⟨x, hx⟩ := card_pos.mp (show 0 < S.card by omega)
  have full (t : G) (pos : 0 < overlap S t) (y : G) (hy : y ∈ S) : y * t ∈ S := by
    by_cases eq : t = 1
    · rwa [eq, mul_one]
    exact card_filter_eq_iff.mp (((counts t eq).resolve_left pos.ne').trans small.symm) y hy
  let f : H → S := fun t => ⟨x * t.val, (t.property x).mp hx⟩
  have surj : Function.Surjective f := by
    rintro ⟨y, hy⟩
    have forward : 0 < overlap S (x⁻¹ * y) :=
      card_pos.mpr ⟨x, mem_filter.mpr ⟨hx, by simpa using hy⟩⟩
    have back : 0 < overlap S (y⁻¹ * x) :=
      card_pos.mpr ⟨y, mem_filter.mpr ⟨hy, by simpa using hx⟩⟩
    have hit : x⁻¹ * y ∈ H := fun z =>
      ⟨full _ forward z, fun h => by
        have := full _ back _ h
        simpa [mul_assoc] using this⟩
    exact ⟨⟨_, hit⟩, Subtype.ext (mul_inv_cancel_left _ _)⟩
  have bij : Function.Bijective f :=
    ⟨fun _ _ eq => Subtype.ext (mul_left_cancel (congrArg Subtype.val eq)), surj⟩
  have dv := H.card_subgroup_dvd_card
  rw [Nat.card_congr (Equiv.ofBijective _ bij), Nat.card_eq_fintype_card,
    Nat.card_eq_fintype_card, Fintype.card_coe, small, size] at dv
  exact (by decide : ¬4 ∣ 10) dv

private theorem five (size : Fintype.card G = 10) (half : S.card = 5)
    (counts : ∀ t, t ≠ 1 → overlap S t = 0 ∨ overlap S t = 4) : False := by
  have image (t : G) (zero : overlap S t = 0) : S.image (· * t) = Sᶜ := by
    apply eq_of_subset_of_card_le
    · intro y hy
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
      exact mem_compl.mpr fun hit =>
        zero.not_gt (card_pos.mpr ⟨x, mem_filter.mpr ⟨hx, hit⟩⟩)
    rw [card_image_of_injective _ (mul_left_injective t), card_compl, size, half]
  have few : (univ.filter (fun t => overlap S t = 0)).card ≤ 1 := by
    apply card_le_one.mpr
    intro t ht u hu
    have agree : S.image (· * t) = S.image (· * u) := (image _ (mem_filter.mp ht).2).trans
      (image _ (mem_filter.mp hu).2).symm
    have same : overlap S (t * u⁻¹) = 5 := by
      refine (card_filter_eq_iff.mpr ?_).trans half
      intro x hx
      have hit : x * t ∈ S.image (· * t) := mem_image.mpr ⟨x, hx, rfl⟩
      rw [agree] at hit
      obtain ⟨y, hy, eq⟩ := mem_image.mp hit
      rwa [← mul_assoc, ← eq, mul_inv_cancel_right]
    by_contra ne
    have := counts (t * u⁻¹) (mt mul_inv_eq_one.mp ne)
    omega
  have mass : ∑ t, overlap S t = 25 := by
    unfold overlap
    simp only [card_filter]
    rw [sum_comm]
    have fixed (x : G) : (∑ t, if x * t ∈ S then 1 else 0) = 5 := by
      refine (Equiv.sum_comp (Equiv.mulLeft x) (fun u => if u ∈ S then 1 else 0)).trans ?_
      rw [← card_filter, show univ.filter (· ∈ S) = S by ext; simp, half]
    simp [fixed, half]
  have lower (t : G) : 4 ≤ overlap S t + 4 * (if overlap S t = 0 then 1 else 0) := by
    by_cases eq : t = 1
    · simp [overlap, eq, half]
    have := counts t eq
    split <;> omega
  have test := sum_le_sum (s := univ) (fun t _ => lower t)
  rw [sum_const, card_univ, size, sum_add_distrib, mass, ← mul_sum, ← card_filter,
    smul_eq_mul] at test
  omega

theorem no_four_overlaps (size : Fintype.card G = 10) (limit : S.card = 4 ∨ S.card = 5)
    (counts : ∀ t, t ≠ 1 → overlap S t = 0 ∨ overlap S t = 4) : False := by
  rcases limit with h | h
  · exact four size h counts
  exact five size h counts

end ConductorDescent.SmallNorm.Time.Ten
