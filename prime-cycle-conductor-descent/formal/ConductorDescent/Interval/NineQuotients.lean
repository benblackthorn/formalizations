module

public import ConductorDescent.Interval.FibreCuts
public import Mathlib.Algebra.Group.Fin.Basic
public import Mathlib.Algebra.Group.TypeTags.Finite
import Mathlib.GroupTheory.Sylow

/-!
# The quotients of orders nine and three

The time group need not be abelian. Dividing by an order-three
subgroup of the centre gives an abelian group of order nine.
It has a further quotient of order three.
-/

public section

namespace ConductorDescent.Interval.Nine

universe u v

open Boundary Finset
open scoped Classical

/-- The multiplicative version of the cyclic group of order three. -/
abbrev Three := Multiplicative (Fin 3)

variable {G : Type u} [Group G] [Fintype G]

theorem quotient (n : Fintype.card G = 27) :
    ∃ (Q : Type u) (_ : AddCommGroup Q) (_ : Fintype Q)
      (π : G →* Multiplicative Q), Function.Surjective π ∧ Fintype.card Q = 9 := by
  let : Fact (Nat.Prime 3) := ⟨by decide⟩
  have order : Nat.card G = 3 ^ 3 := by rw [Nat.card_eq_fintype_card, n]; decide
  obtain ⟨d, pos, size⟩ := IsPGroup.card_center_eq_prime_pow order (by decide)
  obtain ⟨H, hH, sub⟩ := Sylow.exists_subgroup_card_pow_prime_le (n := 1)
    (by decide : Nat.Prime 3) (Subgroup.center G) (by rw [size]; exact pow_dvd_pow 3 pos)
  have normal : H.Normal := Subgroup.normal_of_le_center sub
  have sq : Nat.card (G ⧸ H) = 3 ^ 2 := by
    have h := H.card_eq_card_quotient_mul_card_subgroup
    rw [order, hH] at h
    omega
  let : CommGroup (G ⧸ H) := IsPGroup.commGroupOfCardEqPrimeSq sq
  let : Fintype (G ⧸ H) := Fintype.ofFinite _
  refine ⟨Additive (G ⧸ H), inferInstance, inferInstance, QuotientGroup.mk' H,
    QuotientGroup.mk'_surjective H, ?_⟩
  rw [Fintype.card_additive, ← Nat.card_eq_fintype_card, sq]
  decide

theorem further {Q : Type v} [CommGroup Q] [Fintype Q] (order : Fintype.card Q = 9) :
    ∃ π : Q →* Three, Function.Surjective π := by
  let : Fact (Nat.Prime 3) := ⟨by decide⟩
  have size : Nat.card Q = 9 := by rwa [Nat.card_eq_fintype_card]
  obtain ⟨H, hH⟩ := Sylow.exists_subgroup_card_pow_prime (G := Q) 3 (n := 1)
    (by rw [size]; decide)
  have q : Nat.card (Q ⧸ H) = 3 := by
    have h := H.card_eq_card_quotient_mul_card_subgroup
    rw [size, hH] at h
    omega
  have s : Nat.card Three = 3 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_multiplicative, Fintype.card_fin]
  let e := mulEquivOfPrimeCardEq q s
  exact ⟨e.toMonoidHom.comp (QuotientGroup.mk' H),
    e.surjective.comp (QuotientGroup.mk'_surjective H)⟩

theorem third (n : Fintype.card G = 27) : ∃ π : G →* Three, Function.Surjective π := by
  obtain ⟨Q, _, _, f, onto, size⟩ := quotient n
  obtain ⟨g, surj⟩ := further (Q := Multiplicative Q)
    (by rw [Fintype.card_multiplicative, size])
  exact ⟨g.comp f, surj.comp onto⟩

end ConductorDescent.Interval.Nine
