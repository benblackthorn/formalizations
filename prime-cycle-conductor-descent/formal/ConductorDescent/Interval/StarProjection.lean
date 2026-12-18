module

public import ConductorDescent.Interval.NineQuotients
import ConductorDescent.Interval.StarCases
import Mathlib.GroupTheory.IndexNormal

/-!
# The quotient for populations fourteen and twenty-one

The component of order nine is normal. Its quotient of
order three has a prescribed total of squared populations.
-/

public section

namespace ConductorDescent.Interval.Star

universe u v

open Boundary Finset Gram Gram.Data
open scoped Classical

variable {G : Type u} [Group G] [Fintype G] {S T : Finset G}

private theorem third (n : Fintype.card G = 27) (H : Subgroup G) (size : Fintype.card H = 9) :
    ∃ π : G →* Nine.Three, Function.Surjective π ∧ ∀ x ∈ H, π x = 1 := by
  let : Fact (Nat.Prime 3) := ⟨by decide⟩
  have q : Nat.card (G ⧸ H) = 3 := by
    have h := H.card_eq_card_quotient_mul_card_subgroup
    rw [Nat.card_eq_fintype_card, n, Nat.card_eq_fintype_card (α := H), size] at h
    omega
  have : H.Normal := H.normal_of_index_eq_minFac_card (by
    rw [H.index_eq_card, q, Nat.card_eq_fintype_card, n]
    exact (Nat.prime_three.pow_minFac (by decide : 3 ≠ 0)).symm)
  have s : Nat.card Nine.Three = 3 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_multiplicative, Fintype.card_fin]
  let e := mulEquivOfPrimeCardEq q s
  refine ⟨e.toMonoidHom.comp (QuotientGroup.mk' H),
    e.surjective.comp (QuotientGroup.mk'_surjective H), fun x hx => ?_⟩
  change e (QuotientGroup.mk x) = 1
  rw [(QuotientGroup.eq_one_iff (N := H) x).mpr hx, map_one]

theorem projection (n : Fintype.card G = 27) (s : S.card = 14) (t : T.card = 21)
    (dv : ∀ x, 7 ∣ cross S x + cross T x) :
    ∃ π : G →* Nine.Three, Function.Surjective π ∧
      (∑ y, population π S y ^ 2) + (∑ y, population π T y ^ 2) = 259 := by
  obtain ⟨f, size, total, per⟩ := grouped n s t dv
  obtain ⟨π, onto, inside⟩ := third n _ size
  refine ⟨π, onto, ?_⟩
  let K := univ.filter fun x => π x = 1
  have support : (∑ x ∈ K, f x) = 10 := by
    rw [← total]
    apply sum_subset (subset_univ _)
    intro x _ out
    by_contra ne
    exact out (mem_filter.mpr ⟨mem_univ _, inside x (Subgroup.subset_closure ne)⟩)
  have order := card_quotient onto
  rw [Fintype.card_multiplicative, Fintype.card_fin] at order
  have width : population π univ 1 = 9 := by omega
  have totalK := sum_congr (s₁ := K) rfl (fun x _ => per x)
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, support, ← Nat.cast_sum, ← Nat.cast_sum,
    sum_const, nsmul_eq_mul, show K.card = 9 by
      rw [← width]; unfold K population; congr 2] at totalK
  have kernel (U : Finset G) : (∑ x ∈ K, cross U x) + (∑ y, population π U y ^ 2) =
      9 * U.card := by
    rw [← width, ← kernel_cuts π U]
    unfold K
    congr 3
  have l := kernel S
  have r := kernel T
  rw [s] at l
  rw [t] at r
  omega

end ConductorDescent.Interval.Star
