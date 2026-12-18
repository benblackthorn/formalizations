module

public import ConductorDescent.SmallNorm.EightMarked
import ConductorDescent.SmallNorm.EightSevenths
import ConductorDescent.SmallNorm.Generators

/-!
# Reading the punctured rows at eight

Represent each prescribed multiplier by its exponent relative to
the row phase. One designated exponent may belong to a punctured
pentagon. The other prescribed blocks are punctured triangles.
-/

public section

namespace ConductorDescent.SmallNorm.Eight

open Boundary

variable {ξ a b : ℂ} {k : ℕ} {X R : Multiset ℂ} {S : Finset (Fin 7)}

private theorem pair_at (h : IsPrimitiveRoot ξ 105) (a : ℂ) (i : ℕ) :
    puncture 3 (a * ξ ^ i) =
      ({a * ξ ^ ((i + 35) % 105)} + {a * ξ ^ ((i + 70) % 105)} : Multiset ℂ) := by
  apply add_left_cancel (a := ({a * ξ ^ i} : Multiset ℂ))
  rw [Multiset.singleton_add, recover_puncture (by decide), array_three h, add_assoc,
    mul_assoc, mul_assoc a _ (ξ ^ 70), exponent_add h, exponent_add h]

private theorem four_at (h : IsPrimitiveRoot ξ 105) (a : ℂ) (i : ℕ) :
    puncture 5 (a * ξ ^ i) =
      ({a * ξ ^ ((i + 21) % 105)} + {a * ξ ^ ((i + 42) % 105)} +
      {a * ξ ^ ((i + 63) % 105)} + {a * ξ ^ ((i + 84) % 105)} : Multiset ℂ) := by
  apply add_left_cancel (a := ({a * ξ ^ i} : Multiset ℂ))
  rw [Multiset.singleton_add, recover_puncture (by decide), array_five h]
  simp only [mul_assoc, exponent_add h, add_assoc]

private theorem pairs (p : ℕ) (a b : ℂ) :
    punctures p {a, b} = puncture p a + puncture p b := by simp [punctures]

private theorem four (h : IsPrimitiveRoot ξ 105) (ha : a ∈ roots 7) :
    Fits ξ fourPairs (punctures 3 {a * ξ ^ 30, a * ξ ^ 60, a * ξ ^ 75, a * ξ ^ 90}) := by
  refine ⟨a, -1, root_unit (by decide : 0 < 7) ha, spare, ?_⟩
  rw [fourPairs, array_eight]
  simp (disch := decide) only [Multiset.insert_eq_cons, punctures_cons,
    show ∀ z, punctures 3 ({z} : Multiset ℂ) = puncture 3 z by simp [punctures],
    pair_at h, Nat.reduceAdd, Nat.reduceMod, read_base]
  ac_rfl

private theorem choices (x y z : ℂ)
    (eq : ({x, y, z} : Multiset ℂ) = b ::ₘ R) :
    (b = x ∧ R = {y, z}) ∨ (b = y ∧ R = {x, z}) ∨ (b = z ∧ R = {x, y}) := by
  have hit : b ∈ ({x, y, z} : Multiset ℂ) := by rw [eq]; simp
  simp at hit
  rcases hit with rfl | rfl | rfl
  · left
    exact ⟨rfl, add_left_cancel (a := ({b} : Multiset ℂ))
      (by rw [Multiset.singleton_add, ← eq]; rfl)⟩
  · right; left
    exact ⟨rfl, add_left_cancel (a := ({b} : Multiset ℂ))
      (by rw [Multiset.singleton_add, ← eq, Multiset.singleton_add]
          exact Multiset.cons_swap x b {z})⟩
  right; right
  refine ⟨rfl, add_left_cancel (a := ({b} : Multiset ℂ)) ?_⟩
  rw [Multiset.singleton_add, ← eq, Multiset.singleton_add]
  exact (congrArg (x ::ₘ ·) (Multiset.cons_swap y b 0)).trans (Multiset.cons_swap x b {y})

private theorem one_long (h : IsPrimitiveRoot ξ 105) (ha : a ∈ roots 7)
    (eq : ({a, a * ξ ^ 15, a * ξ ^ 45} : Multiset ℂ) = b ::ₘ R) :
    ∃ i, Fits ξ (mixed i) (puncture 5 b + punctures 3 R) := by
  have zero : a * ξ ^ 0 = a := by simp
  have forms := choices (a * ξ ^ 0) (a * ξ ^ 15) (a * ξ ^ 45) (b := b) (R := R)
    (by rwa [zero])
  rcases forms with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · refine ⟨0, a, -1, root_unit (by decide : 0 < 7) ha, spare, ?_⟩
    rw [show mixed 0 = ![21, 42, 63, 84, 50, 85, 80, 10] by rfl, array_eight, pairs]
    simp (disch := decide) only [four_at h, pair_at h, Nat.reduceAdd, Nat.reduceMod, read_base]
    ac_rfl
  · refine ⟨1, a, -1, root_unit (by decide : 0 < 7) ha, spare, ?_⟩
    rw [show mixed 1 = ![36, 57, 78, 99, 35, 70, 80, 10] by rfl, array_eight, pairs]
    simp (disch := decide) only [four_at h, pair_at h, Nat.reduceAdd, Nat.reduceMod, read_base]
    ac_rfl
  refine ⟨2, a, -1, root_unit (by decide : 0 < 7) ha, spare, ?_⟩
  rw [show mixed 2 = ![66, 87, 3, 24, 35, 70, 50, 85] by rfl, array_eight, pairs]
  simp (disch := decide) only [four_at h, pair_at h, Nat.reduceAdd, Nat.reduceMod, read_base]
  ac_rfl

private theorem free (h : IsPrimitiveRoot ξ 105) (ha : a ∈ roots 7)
    (hk : 0 < k) (hb : b ∈ roots k) :
    ∃ t : Fin (21 + 1), Fits ξ (freeFive (offset t))
      (({a, a * ξ ^ 15, a * ξ ^ 45} : Multiset ℂ) + cycleBag 5 b) := by
  have unit := root_unit (by decide : 0 < 7) ha
  obtain ⟨t, z, c, hz, eq, block⟩ := free_block h (by decide : Nat.Prime 5) (s := 21)
    rfl unit (root_unit hk hb)
  refine ⟨t, a, z, unit, hz, ?_⟩
  rw [eq, array_five h, freeFive, array_eight,
    show ({a, a * ξ ^ 15, a * ξ ^ 45} : Multiset ℂ) =
      {a} + {a * ξ ^ 15} + {a * ξ ^ 45} by simp]
  simp only [block]
  rw [read_base _ _ (by decide : 0 < 105), read_base _ _ (by decide : 15 < 105),
    read_base _ _ (by decide : 45 < 105), pow_zero, mul_one]
  ac_rfl

theorem seventh_fits (ho : Odd k) (least : 3 = k.minFac) (sd : 7 ∣ k)
    (part : SeventhPart S) (legal : AllLetters k X)
    (len : X.card = 8) (sum : X.sum = (seventhBag S).sum) :
    ∃ ξ : ℂ, IsPrimitiveRoot ξ 105 ∧ ∃ Y, Second Y ∧ Fits ξ Y X := by
  obtain ⟨T, three, side, a, ha, v, hv, left, right⟩ := seventh_coordinates part
  obtain ⟨ξ, h, _, _, rfl⟩ :=
    generator (root_primitive 3 (by decide)) (root_primitive 5 (by decide)) hv
  simp only [← pow_mul, Nat.reduceMul] at left right
  refine ⟨ξ, h, ?_⟩
  rcases eight_seventh_inventory ho least sd three side legal len sum with
    ⟨b, hb, rfl⟩ | rfl | ⟨z, R, eq, rfl⟩
  · rw [left]
    obtain ⟨t, fits⟩ := free h ha ho.pos hb
    exact ⟨_, .inl ⟨t, rfl⟩, fits⟩
  · rw [right]
    exact ⟨_, .inr (.inr (.inl rfl)), four h ha⟩
  rw [left] at eq
  obtain ⟨i, fits⟩ := one_long h ha eq
  exact ⟨_, .inr (.inr (.inr (.inr ⟨i, rfl⟩))), fits⟩

end ConductorDescent.SmallNorm.Eight
