module

public import ConductorDescent.SmallNorm.EightCompare
public import ConductorDescent.SmallNorm.EightFifteen
import ConductorDescent.SmallNorm.Generators

/-!
# Reading the fifteenth-root companions

Cancel the four prescribed entries from the two possible completed
lists. For a free triangle only the relative phase modulo third
roots can change the list.
-/

public section

namespace ConductorDescent.SmallNorm.Eight

open Boundary

variable {k : ℕ} {u w ξ b : ℂ} {X : Multiset ℂ}

theorem exponent_add (h : IsPrimitiveRoot ξ 105) (i j : ℕ) :
    ξ ^ i * ξ ^ j = ξ ^ ((i + j) % 105) := by rw [mod_power h, pow_add]

private theorem inverse_fifth (h : IsPrimitiveRoot ξ 105) : (ξ ^ 21)⁻¹ = ξ ^ 84 := by
  apply ((mul_eq_one_iff_eq_inv₀ (pow_ne_zero 21 (h.ne_zero (by decide)))).mp _).symm
  rw [← pow_add]
  exact h.pow_eq_one

private theorem marks (u w : ℂ) :
    fifteenBag u w = ({1} + {w ^ 2} + {u} + {u⁻¹} : Multiset ℂ) := by
  simp [fifteenBag]

private theorem triangle_case (h : IsPrimitiveRoot ξ 105) (hk : 0 < k) (hb : b ∈ roots k)
    (eq : X + fifteenBag (ξ ^ 21) (ξ ^ 35) = cycleBag 3 1 +
      (cycleBag 3 (ξ ^ 21) + (cycleBag 3 (ξ ^ 21)⁻¹ + cycleBag 3 b))) :
    ∃ t : Fin (35 + 1), Fits ξ (freeThree (offset t)) X := by
  obtain ⟨t, z, c, hz, same, block⟩ := free_block h (by decide : Nat.Prime 3) (s := 35)
    rfl (a := 1) (by simp) (root_unit hk hb)
  refine ⟨t, 1, z, by simp, hz, ?_⟩
  apply add_right_cancel (b := fifteenBag (ξ ^ 21) (ξ ^ 35))
  rw [eq, same, inverse_fifth h, freeThree, array_eight]
  simp only [block, array_three h, marks, inverse_fifth h,
    show (ξ ^ 35) ^ 2 = ξ ^ 70 from (pow_mul _ 35 2).symm, one_mul, pow_zero,
    exponent_add h, Nat.reduceAdd, Nat.reduceMod]
  rw [read_base _ _ (by decide : 35 < 105), read_base _ _ (by decide : 56 < 105),
    read_base _ _ (by decide : 91 < 105), read_base _ _ (by decide : 14 < 105),
    read_base _ _ (by decide : 49 < 105)]
  ac_rfl

private theorem heptagon_case (h : IsPrimitiveRoot ξ 105)
    (eq : X + fifteenBag (ξ ^ 21) (ξ ^ 35) = cycleBag 5 1 + cycleBag 7 ((ξ ^ 35) ^ 2)) :
    Fits ξ long X := by
  refine ⟨1, -1, by simp, spare, ?_⟩
  apply add_right_cancel (b := fifteenBag (ξ ^ 21) (ξ ^ 35))
  rw [eq, long, array_eight]
  simp only [array_five h, array_seven h, marks, inverse_fifth h,
    show (ξ ^ 35) ^ 2 = ξ ^ 70 from (pow_mul _ 35 2).symm, one_mul,
    exponent_add h, Nat.reduceAdd, Nat.reduceMod]
  rw [read_base _ _ (by decide : 42 < 105), read_base _ _ (by decide : 63 < 105),
    read_base _ _ (by decide : 85 < 105), read_base _ _ (by decide : 100 < 105),
    read_base _ _ (by decide : 10 < 105), read_base _ _ (by decide : 25 < 105),
    read_base _ _ (by decide : 40 < 105), read_base _ _ (by decide : 55 < 105)]
  ac_rfl

theorem marked_fits (ho : Odd k) (least : 3 = k.minFac) (dv : 15 ∣ k)
    (hu : IsPrimitiveRoot u 5) (hw : IsPrimitiveRoot w 3) (legal : AllLetters k X)
    (size : X.card = 8) (zero : X.sum + (fifteenBag u w).sum = 0) :
    ∃ ξ : ℂ, IsPrimitiveRoot ξ 105 ∧ ∃ Y, Second Y ∧ Fits ξ Y X := by
  obtain ⟨ξ, h, rfl, rfl, _⟩ := generator hw hu (root_primitive 7 (by decide))
  refine ⟨ξ, h, ?_⟩
  rcases fifteen_inventory ho least dv hu hw legal size zero with ⟨b, hb, eq⟩ | eq
  · obtain ⟨t, fits⟩ := triangle_case h ho.pos hb eq
    exact ⟨_, .inr (.inl ⟨t, rfl⟩), fits⟩
  exact ⟨_, .inr (.inr (.inr (.inl rfl))), heptagon_case h eq⟩

end ConductorDescent.SmallNorm.Eight
