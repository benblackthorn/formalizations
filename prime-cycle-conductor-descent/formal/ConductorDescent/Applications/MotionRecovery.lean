module

public import ConductorDescent.Applications.MotionHat
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.ZMod

/-!
# Recovery from three frequencies

The nonzero frequencies are the two orbits of one and two
under multiplication by five. Vanishing propagates along each
orbit by Frobenius. Orthogonality then recovers the whole word.
-/

public section

namespace ConductorDescent.Motion

open BinaryOverlap

private theorem orbits :
    ∀ a : ZMod 29, a ≠ 0 → ∃ j : Fin 14, ∃ b : ZMod 29,
      (b = 1 ∨ b = 2) ∧ a = ((5 ^ j.val : ℕ) : ZMod 29) * b := by
  decide +kernel

variable {K : Type*} [Field K] [CharP K 5] {ω : K} {u : ResidueWord}

private theorem frobenius_zero (hω : IsPrimitiveRoot ω 29) {j : ZMod 29}
    (hz : hat ω j u = 0) (n : ℕ) : hat ω (((5 ^ n : ℕ) : ZMod 29) * j) u = 0 := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  let f := ZMod.castHom (dvd_refl 5) K
  have hf (x : ZMod 5) : iterateFrobenius K 5 n (f x) = f x := by
    rw [← ZMod.natCast_zmod_val x, map_natCast, map_natCast]
  have he := congrArg (iterateFrobenius K 5 n) hz
  rw [hat, map_sum, map_zero] at he
  unfold f at hf
  simp only [map_mul, hf] at he
  simp only [iterateFrobenius_def] at he
  simp only [hat, mul_assoc, char_smul hω]
  exact he

private theorem all_chars (hω : IsPrimitiveRoot ω 29) (hz : ∀ j, hat ω j u = 0)
    (t : ZMod 29) : u (Multiplicative.ofAdd t) = 0 := by
  let f := ZMod.castHom (dvd_refl 5) K
  have he : (∑ j, hat ω j u * χ ω (j * -t)) = 0 := by
    simp only [hz, zero_mul, Finset.sum_const_zero]
  have hs (i j) : f (u i) * χ ω (j * i.toAdd) * χ ω (j * -t) =
      f (u i) * χ ω (j * (i.toAdd - t)) := by
    rw [mul_assoc, ← char_add hω, ← mul_add, sub_eq_add_neg]
  unfold f at hs
  simp_rw [hat, Finset.sum_mul, hs] at he
  rw [Finset.sum_comm, ← Multiplicative.ofAdd.sum_comp] at he
  simp_rw [← Finset.mul_sum, orthogonal hω, sub_eq_zero] at he
  simp only [toAdd_ofAdd, mul_ite, mul_zero, Fintype.sum_ite_eq'] at he
  have h₁ : (↑(29 : ℕ) : K) ≠ 0 := mt (CharP.cast_eq_zero_iff K 5 _).mp (by decide)
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  exact f.injective (by rw [map_zero]; exact (mul_eq_zero.mp he).resolve_right h₁)

theorem three_chars (hω : IsPrimitiveRoot ω 29)
    (h₀ : hat ω 0 u = 0) (h₁ : hat ω 1 u = 0) (h₂ : hat ω 2 u = 0) : u = 0 := by
  apply funext
  intro t
  apply all_chars hω _ t.toAdd
  intro j
  by_cases hj : j = 0
  · exact hj ▸ h₀
  obtain ⟨n, b, hb, rfl⟩ := orbits j hj
  apply frobenius_zero hω
  rcases hb with rfl | rfl
  · exact h₁
  exact h₂

end ConductorDescent.Motion
