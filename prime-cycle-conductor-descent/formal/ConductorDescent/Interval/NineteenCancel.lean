module

public import ConductorDescent.Interval.NineteenLengths
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Subgroup

/-!
# Cancelling the incomplete pentagon

In the group algebra over the field with nineteen elements, the
nineteenth power of the reversed four-site mask is four times
the identity. Convolution by this mask can be cancelled.
-/

public section

namespace ConductorDescent.Interval.Nineteen

open Boundary Finset SmallNorm Strict Time
open scoped Classical

universe u

variable {G : Type u} [Fintype G] [Group G]

open MonoidAlgebra

private theorem cancel {G : Type u} [CommGroup G] [Fintype G]
    (size : Fintype.card G = 19) (P S T : Finset G) (four : P.card = 4)
    (same : ∀ t, cuts P S t = cuts P T t) : S = T := by
  let : Fact (Nat.Prime 19) := ⟨by decide⟩
  let : CharP (MonoidAlgebra (ZMod 19) G) 19 := ⟨fun n => by
    rw [MonoidAlgebra.natCast_def, single_eq_zero, ZMod.natCast_eq_zero_iff]⟩
  let F : MonoidAlgebra (ZMod 19) G := ∑ x ∈ P, single x⁻¹ 1
  let M (U : Finset G) : MonoidAlgebra (ZMod 19) G := ∑ x ∈ U, single x 1
  have digit (U : Finset G) (x : G) :
      (M U).coeff x = if x ∈ U then 1 else 0 := by
    simp [M, coeff_sum, Finsupp.single_apply]
  have count (U : Finset G) (t : G) : (F * M U).coeff t = (cuts P U t : ZMod 19) := by
    unfold F
    rw [sum_mul, coeff_sum, sum_apply, cuts, card_filter]
    simp only [coeff_single_mul_apply, inv_inv, digit, one_mul, Nat.cast_sum, Nat.cast_ite,
      Nat.cast_one, Nat.cast_zero]
  have equal : F * M S = F * M T := by
    apply MonoidAlgebra.ext
    apply Finsupp.ext
    intro t
    rw [count, count, same]
  have lift : F ^ 19 = single 1 (4 : ZMod 19) := by
    have one (x : G) : x ^ 19 = 1 := size ▸ pow_card_eq_one
    rw [← frobenius_def]
    unfold F
    rw [map_sum]
    simp only [frobenius_def, single_pow, one, one_pow, sum_const, four]
    norm_num [show (4 : ℕ) = 1 + 1 + 1 + 1 by decide, add_smul, ← single_add]
  have eq : single 1 (4 : ZMod 19) * M S = single 1 (4 : ZMod 19) * M T := by
    rw [← lift, pow_succ F 18, mul_assoc, equal, ← mul_assoc]
  ext x
  have atX := congrArg (fun u : MonoidAlgebra (ZMod 19) G => u.coeff x) eq
  simp only [coeff_single_mul_apply, inv_one, one_mul, digit] at atX
  by_cases a : x ∈ S <;> by_cases b : x ∈ T <;> simp [a,b] at atX ⊢ <;>
    exact absurd atX (by decide)

theorem cancel_four {P S T : Finset G} (size : Fintype.card G = 19) (four : P.card = 4)
    (same : ∀ t, cuts P S t = cuts P T t) : S = T := by
  let : Fact (Nat.Prime 19) := ⟨by decide⟩
  let : IsCyclic G := isCyclic_of_prime_card (Nat.card_eq_fintype_card.trans size)
  let : CommGroup G := IsCyclic.commGroup
  exact cancel size P S T four same

end ConductorDescent.Interval.Nineteen
