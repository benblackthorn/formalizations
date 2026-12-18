module

public import ConductorDescent.Applications.BandNonconstant
import ConductorDescent.Applications.MotionRecovery
import ConductorDescent.Applications.RefinementFourier
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Detecting the endpoint correlation on one of two frequencies

Subtract the mean and apply recovery from the two Frobenius
orbits. This selects a character on which the endpoint norms
do not cancel.
-/

public section

namespace ConductorDescent.HeightFactors

open Motion Crossings

open BinaryOverlap

variable {K : Type*} [Field K] [CharP K 5] {ω : K}

omit [CharP K 5] in
theorem char_sum (hω : IsPrimitiveRoot ω 29) {j : ZMod 29} (hj : j ≠ 0) :
    (∑ i : CyclicTime 29, χ ω (j * i.toAdd)) = 0 := by
  rw [← Multiplicative.ofAdd.sum_comp]
  simp only [toAdd_ofAdd, mul_comm j, orthogonal hω, ite_eq_right hj]

theorem detects (hω : IsPrimitiveRoot ω 29) {u : ResidueWord}
    (h : ¬∀ t, u t = u 1) : ∃ j : ZMod 29, (j = 1 ∨ j = 2) ∧ hat ω j u ≠ 0 := by
  by_contra! hn
  let m : ZMod 5 := -(∑ i, u i)
  let v : ResidueWord := fun _ => m
  have h₀ : hat ω 0 (u - v) = 0 := by
    have hq : (Fintype.card (CyclicTime 29) : ZMod 5) = -1 := by
      rw [show Fintype.card (CyclicTime 29) = 29 from ZMod.card 29]
      decide
    have hs : ∑ i, (u - v) i = 0 := by
      simp only [Pi.sub_apply, v, m, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul, hq, neg_one_mul, neg_neg, sub_self]
    simp only [hat, zero_mul, char_zero, mul_one, ← map_sum, hs, map_zero]
  have hz (j : ZMod 29) (hj : j = 1 ∨ j = 2) : hat ω j (u - v) = 0 := by
    have ht : j ≠ 0 := by rcases hj with rfl | rfl <;> decide
    rw [hat_sub, hn j hj]
    simp only [hat, v, ← Finset.mul_sum, char_sum hω ht, mul_zero, sub_zero]
  have hv : u = v := sub_eq_zero.mp (three_chars hω h₀ (hz _ (.inl rfl)) (hz _ (.inr rfl)))
  exact h (fun t => by rw [hv])

theorem frequency (hω : IsPrimitiveRoot ω 29)
    {U V : Heights} {a b : ℤ} {w : ℕ}
    (h : Band U a w) (g : Band V b w) (hc : Counts 0 U V)
    (hi : (∃ i, a < U i ∧ U i < a + w) ∨ (∃ i, b < V i ∧ V i < b + w)) :
    ∃ j : ZMod 29, (j = 1 ∨ j = 2) ∧
      hat ω j (sameEnd U a w) + hat ω j (sameEnd V b w) ≠ 0 := by
  obtain ⟨j, hj, hh⟩ := detects hω (u := sameEnd U a w + sameEnd V b w) (nonconstant h g hc hi)
  exact ⟨j, hj, by rwa [Refinement.hat_add] at hh⟩

end ConductorDescent.HeightFactors
