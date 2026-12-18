module

public import ConductorDescent.SmallNorm.HalfTest
import ConductorDescent.SmallNorm.PowerPeriods
import Mathlib.GroupTheory.Sylow

/-!
# Two orbits of size five

At order ten the two cosets of a Sylow five-subgroup give a
partition into halves. The quotient law can be read directly from
the two equal sizes. Every nonidentity shift preserving a side
gives a cyclic ordering on both sides.
-/

public section

namespace ConductorDescent.SmallNorm.Time.Ten

open Finset

universe u

variable {G : Type u} [Group G] [Fintype G] {s : G → Bool} {g : G}

/-- A partition by an index-two subgroup. -/
structure Sides (s : G → Bool) : Prop where
  halves : Halves 5 s
  one : s 1 = true
  same : ∀ x t, s x = s (x * t) ↔ s t = true

theorem partition (size : Fintype.card G = 10) : ∃ s : G → Bool, Sides s := by
  classical
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  obtain ⟨H, card⟩ := Sylow.exists_subgroup_card_pow_prime (G := G) 5 (n := 1)
    (by rw [Nat.card_eq_fintype_card, size]; decide)
  let s (x : G) := decide (x ∈ H)
  let T := univ.filter fun x => x ∈ H
  let U := univ.filter fun x => x ∉ H
  have five : T.card = 5 := by
    dsimp only [T]
    rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
    exact card
  have other : U.card = 5 := by
    have eq : T.card + U.card = 10 := (card_filter_add_card_filter_not _).trans
      (card_univ.trans size)
    omega
  have half : Halves 5 s := by
    constructor
    · simpa [s, ← card_filter] using five
    simpa [s, card_filter, ite_not] using (show (univ.filter (fun x => x ∉ H)).card = 5
      from other)
  refine ⟨s, half, by simp [s], fun x t => ?_⟩
  have inside (hx : x ∈ H) : x * t ∈ H ↔ t ∈ H :=
    ⟨fun ht => by simpa using H.mul_mem (H.inv_mem hx) ht, fun ht => H.mul_mem hx ht⟩
  by_cases hx : x ∈ H
  · simp [s, hx, inside hx]
  have eq : T.image (x * ·) = U := by
    apply eq_of_subset_of_card_le
    · intro z hz
      obtain ⟨y, hy, rfl⟩ := mem_image.mp hz
      exact mem_filter.mpr ⟨mem_univ _, fun h =>
        hx (by simpa using H.mul_mem h (H.inv_mem (mem_filter.mp hy).2))⟩
    rw [card_image_of_injective _ (mul_right_injective x), other, five]
  have equiv : x * t ∉ H ↔ t ∈ H := by
    rw [← show x * t ∈ U ↔ x * t ∉ H by simp [U], ← eq]
    simp [T]
  simp [s, hx, equiv]

theorem Sides.order (h : Sides s) (inside : s g = true) (ne : g ≠ 1) : orderOf g = 5 := by
  have stable := stable_card (t := g) (univ.filter fun x => s x = true) (fun x hx =>
    mem_filter.mpr ⟨mem_univ _, ((h.same x g).mpr inside).symm.trans (mem_filter.mp hx).2⟩)
  rw [card_filter, h.halves.1] at stable
  exact ((Nat.dvd_prime (by decide : Nat.Prime 5)).mp stable).resolve_left
    (fun e => ne (orderOf_eq_one_iff.mp e))

theorem Sides.orbit (h : Sides s) (inside : s g = true) (x : G) (i : ℕ) :
    s (x * g ^ i) = s x := by
  induction i with
  | zero => simp
  | succ i ih => rw [pow_succ, ← mul_assoc, ← (h.same _ _).mpr inside, ih]

theorem Sides.outer_order (sides : Sides s) (size : Fintype.card G = 10) {t : G}
    (out : s t ≠ true) :
    orderOf t = 2 ∨ orderOf t = 10 := by
  have dvd : orderOf t ∣ 10 := size ▸ orderOf_dvd_card
  have square : s (t ^ 2) = true := by
    rw [sq]
    have := sides.same t t
    grind
  have five : s (t ^ 5) ≠ true := by
    rw [show 5 = 1 + 2 * 2 from rfl, pow_add, pow_one, pow_mul, sides.orbit square]
    exact out
  have val : ∀ n : Fin 11, n.val ∣ 10 → n.val = 1 ∨ n.val = 2 ∨ n.val = 5 ∨ n.val = 10 := by
    decide
  rcases val ⟨_, Nat.lt_succ_of_le (Nat.le_of_dvd (by decide) dvd)⟩ dvd with h | h | h | h
  · exact (out (by rw [orderOf_eq_one_iff.mp h, sides.one])).elim
  · exact .inl h
  · exact (five (by rw [← show orderOf t = 5 from h, pow_orderOf_eq_one, sides.one])).elim
  exact .inr h

end ConductorDescent.SmallNorm.Time.Ten
