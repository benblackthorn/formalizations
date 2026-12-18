module

public import ConductorDescent.Applications.NonzeroProduct
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.ZMod
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

/-!
# Cancellation against one common mask

Two nonempty proper masks of the same size cannot have a
constant sum of indicators in characteristic five. Otherwise
they would be complementary subsets on an odd number of sites.
-/

public section

namespace ConductorDescent

open BinaryOverlap

variable {K : Type*} [Field K] {ω : K}

private theorem read_site (hω : IsPrimitiveRoot ω 29) (S : Finset (ZMod 29)) (a : ZMod 29) :
    (∑ j : ZMod 29, (∑ x ∈ S, χ ω (j * x)) * χ ω (j * -a)) =
      if a ∈ S then (↑(29 : ℕ) : K) else 0 := by
  simp_rw [Finset.sum_mul, ← char_add hω, ← mul_add, ← sub_eq_add_neg]
  rw [Finset.sum_comm]
  simp_rw [orthogonal hω, sub_eq_zero]
  rw [Finset.sum_ite_eq']

variable {S T U : Finset (ZMod 29)}

private theorem complementary [CharP K 5] (hω : IsPrimitiveRoot ω 29)
    (hs : BlockSize S) (he : S.card = T.card)
    (hz : ∀ j : ZMod 29, j ≠ 0 →
      (∑ x ∈ S, χ ω (j * x)) + (∑ x ∈ T, χ ω (j * x)) = 0) : False := by
  have hn : (↑(29 : ℕ) : K) ≠ 0 := mt (CharP.cast_eq_zero_iff K 5 29).mp (by decide)
  have equal (x y : ZMod 29) :
      (if x ∈ S then (↑(29 : ℕ) : K) else 0) + (if x ∈ T then (↑(29 : ℕ) : K) else 0) =
      (if y ∈ S then (↑(29 : ℕ) : K) else 0) + (if y ∈ T then (↑(29 : ℕ) : K) else 0) := by
    rw [← read_site hω, ← read_site hω, ← read_site hω, ← read_site hω,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← add_mul, ← add_mul]
    by_cases hj : j = 0
    · rw [hj, zero_mul, zero_mul]
    rw [hz j hj, zero_mul, zero_mul]
  have split (x y : ZMod 29) (hx : x ∈ S) (hy : y ∉ S) : x ∉ T ∧ y ∈ T := by
    have eq := equal x y
    rw [ite_eq_left hx, ite_eq_right hy, zero_add] at eq
    have h₂ : (↑(29 : ℕ) : K) + ↑(29 : ℕ) ≠ 0 := by
      rw [← Nat.cast_add]
      exact mt (CharP.cast_eq_zero_iff K 5 _).mp (by decide)
    split_ifs at eq <;> simp_all only [add_zero, add_eq_left] <;> tauto
  obtain ⟨x, hx⟩ := Finset.card_pos.mp hs.1
  obtain ⟨y, hy⟩ := Finset.card_pos.mp
    (show 0 < Sᶜ.card by rw [Finset.card_compl, ZMod.card]; exact Nat.sub_pos_of_lt hs.2.1)
  have ht : T = Sᶜ := by
    ext i
    rw [Finset.mem_compl]
    by_cases hi : i ∈ S
    · exact iff_of_false (split i y hi (Finset.mem_compl.mp hy)).1 (not_not.mpr hi)
    exact iff_of_true (split x i hx hi).2 hi
  rw [ht, Finset.card_compl, ZMod.card] at he
  omega

private theorem primitive_power (hω : IsPrimitiveRoot ω 29)
    {j : ZMod 29} (hj : j ≠ 0) : IsPrimitiveRoot (ω ^ j.val) 29 := by
  apply hω.pow_of_coprime
  exact (((by decide : Nat.Prime 29).coprime_iff_not_dvd).mpr fun hd =>
    (ZMod.val_lt j).not_ge (Nat.le_of_dvd
      (Nat.pos_of_ne_zero (mt (ZMod.val_eq_zero j).mp hj)) hd)).symm

theorem two_equal_masks (hs : BlockSize S) (he : S.card = T.card) (hu : BlockSize U) :
    ¬ ∀ d, 5 ∣ differenceCount S U d + differenceCount T U d := by
  intro h
  have : NeZero (↑(29 : ℕ) : ZMod 5) := ⟨by decide⟩
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  obtain ⟨ω, hω⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot
    (AlgebraicClosure (ZMod 5)) 29
  apply complementary hω hs he
  intro j hj
  have hp := primitive_power hω hj
  have hg (x : ZMod 29) : χ ω (j * x) = (ω ^ j.val) ^ x.val := by
    rw [pow_right_comm]
    simpa only [ZMod.natCast_zmod_val] using! char_smul hω j.val x
  simp_rw [hg]
  apply (mul_eq_zero.mp _).resolve_right (hu.spectrum hp.inv)
  rw [add_mul, difference_transform hp, difference_transform hp, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun d _ => ?_
  rw [← add_mul, ← Nat.cast_add, (CharP.cast_eq_zero_iff _ 5 _).mpr (h d), zero_mul]

end ConductorDescent
