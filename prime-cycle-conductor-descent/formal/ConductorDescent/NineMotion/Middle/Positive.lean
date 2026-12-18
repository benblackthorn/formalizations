module

public import ConductorDescent.NineMotion.Middle.Mass
public import ConductorDescent.NineMotion.AtThree
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-!
# A short list of necessary conditions for the two middle levels

Subtract a constant so that the pooled score at lag zero is fifteen.
All the remaining entries are divisible by five. Every translate of
a zero-sum weight has zero contribution from the subtracted constant.
-/

public section

namespace ConductorDescent.NineMotion.Middle

open Finset HeightFactors

/-- Conditions on the scaled difference profile. -/
structure Conditions (m : ℤ) (v : Weights) : Prop where
  at_zero : v 0 = 3
  total : inventory m (∑ i, v i)
  lower : ∀ i, 15 ≤ 5 * v i + m
  skew : ∀ i, v i - v (-i) ≤ 2
  unique : ∀ i j, v i - v (-i) = 2 → v j - v (-j) = 2 → i = j
  positive : ∀ a b : Weights, (∑ i, a i) = 0 → (∑ i, b i) = 0 →
    0 ≤ ∑ i, v i * test a b i

variable {S T U V : Mask} {p q : ℕ}

private theorem integral {i : Site} (h : profile S T i + profile U V i = 0) :
    (5 : ℤ) ∣ score S T i + score U V i - (size S T + size U V - 15) := by
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 5).mp
  rw [← h]
  simp only [profile, score, size, Int.cast_sub, Int.cast_add, Int.cast_natCast,
    Int.cast_ofNat, show (15 : ZMod 5) = 0 by decide]
  ring

private theorem nonnegative {v : Weights}
    (ht : ∀ d, 5 * v d + (size S T + size U V - 15) = score S T d + score U V d)
    {a b : Weights} (ha : ∑ i, a i = 0) (hb : ∑ i, b i = 0) :
    0 ≤ ∑ d, v d * test a b d := by
  have he := sum_congr (s₁ := univ) rfl
    (fun d _ => congrArg (fun z => z * test a b d) (ht d))
  simp only [add_mul, mul_assoc, sum_add_distrib, ← mul_sum, test_zero ha hb, mul_zero,
    add_zero] at he
  have hl := add_nonneg (test_nonneg S T a b) (test_nonneg U V a b)
  omega

theorem obtain_profile (h : ProductSize S T 1 1) (g : ProductSize U V p q)
    (hu : p+q ≤ 3) (hc : ∀ d, profile S T d + profile U V d = 0) :
    ∃ v, Conditions (size S T + size U V) v ∧
      ∀ d, 5 * v d + (size S T + size U V - 15) = score S T d + score U V d := by
  choose v hv using fun i => integral (hc i)
  have ht (d : Site) : 5 * v d + (size S T + size U V - 15) = score S T d + score U V d := by
    have := hv d
    omega
  have H (d : Site) : v d - v (-d) ≤ 2 ∧
      (v d - v (-d) = 2 → 5 ≤ differenceCount S T d) := by
    have := skew_two h g hu d
    have := ht d
    have := ht (-d)
    omega
  refine ⟨v, ⟨?_, mass h g hu ht, ?_, fun i => (H i).1, ?_,
    fun _ _ ha hb => nonnegative ht ha hb⟩, ht⟩
  · have he := ht 0
    rw [diagonal h.apart, diagonal g.apart] at he
    omega
  · intro i
    have he := ht i
    unfold score at he
    omega
  · exact fun _ _ hi hj => one_shift h ((H _).2 hi) ((H _).2 hj)

end ConductorDescent.NineMotion.Middle
