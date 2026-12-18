module

public import ConductorDescent.Applications.TimeCharacter
public import Mathlib.Algebra.CharP.Lemmas

/-!
# Conjugation on time characters in characteristic five

The seventh Frobenius power inverts the time root. A product of
squares with fixed square roots still has a fixed square root.
The constant three admits none.
-/

public section

namespace ConductorDescent.Progression

open BinaryOverlap

/-- Conjugation on the time character field. -/
@[expose]
def bar (K : Type*) [Field K] [CharP K 5] : K →+* K := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  exact iterateFrobenius K 5 7

variable {K : Type*} [Field K] [CharP K 5] {ω : K}

theorem bar_primitive (hω : IsPrimitiveRoot ω 29) : bar K ω = ω⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  change ω ^ (5 ^ 7 : ℕ) * ω = 1
  rw [← pow_succ]
  exact (hω.pow_eq_one_iff_dvd _).mpr (by decide)

theorem bar_character (hω : IsPrimitiveRoot ω 29) (t : ZMod 29) :
    bar K (χ ω t) = (χ ω t)⁻¹ := by
  rw [χ, map_pow, bar_primitive hω, inv_pow]

omit [CharP K 5] in
theorem char_primitive (hω : IsPrimitiveRoot ω 29) {t : ZMod 29} (ht : t ≠ 0) :
    IsPrimitiveRoot (χ ω t) 29 := by
  apply hω.pow_of_coprime
  rw [Nat.coprime_comm, (by decide : Nat.Prime 29).coprime_iff_not_dvd]
  exact fun h => t.val_lt.not_ge (Nat.le_of_dvd
    (Nat.pos_of_ne_zero (mt (ZMod.val_eq_zero _).mp ht)) h)

/-- A square with a root fixed by the time conjugation. -/
@[expose]
def FixedSquare (x : K) : Prop := ∃ y : K, bar K y = y ∧ y ^ 2 = x

theorem FixedSquare.mul {x y : K} (hx : FixedSquare x) (hy : FixedSquare y) :
    FixedSquare (x * y) := by
  obtain ⟨u, hu, rfl⟩ := hx
  obtain ⟨v, hv, rfl⟩ := hy
  exact ⟨u * v, by rw [map_mul, hu, hv], mul_pow _ _ _⟩

theorem five_zero (K : Type*) [Field K] [CharP K 5] : (5 : K) = 0 := by
  simpa using CharP.cast_eq_zero K 5

theorem two_ne (K : Type*) [Field K] [CharP K 5] : (2 : K) ≠ 0 := by
  simpa using mt (CharP.cast_eq_zero_iff K 5 2).mp (by decide)

theorem three_ne (K : Type*) [Field K] [CharP K 5] : (3 : K) ≠ 0 := by
  simpa using mt (CharP.cast_eq_zero_iff K 5 3).mp (by decide)

theorem three_nonsquare (K : Type*) [Field K] [CharP K 5] :
    ¬ FixedSquare (3 : K) := by
  rintro ⟨x, hx, hs⟩
  have he : (3 : K) ^ 2 = -1 := by
    apply eq_neg_of_add_eq_zero_left
    rw [show (3 : K) ^ 2 + 1 = 2 * 5 by norm_num, five_zero, mul_zero]
  have hh : bar K x = -x := by
    change x ^ (5 ^ 7 : ℕ) = _
    rw [show (5 : ℕ) ^ 7 = 2 * (2 * 19531) + 1 by decide, pow_succ,
      pow_mul, hs, pow_mul, he, Odd.neg_one_pow (by decide : Odd 19531), neg_one_mul]
  have hx₀ : x ≠ 0 := by
    intro h
    exact three_ne K (by rw [← hs, h]; simp)
  apply mul_ne_zero (two_ne K) hx₀
  rw [two_mul]
  exact eq_neg_iff_add_eq_zero.mp (hx.symm.trans hh)

end ConductorDescent.Progression
