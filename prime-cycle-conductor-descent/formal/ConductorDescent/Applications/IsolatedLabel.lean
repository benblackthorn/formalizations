module

public import ConductorDescent.Applications.LetterPositions
import ConductorDescent.Boundary.Roots

/-!
# A nonidentity label cannot occur once up to inversion

An isolated pentagon would have its five distinct positions equal by
moment balance. The self-inverse label minus one needs a separate
argument using its letter minus one as a reference.
-/

public section

namespace ConductorDescent

variable {n r : ℕ} [NeZero n] {A B : CyclicTime n → ℂ} {z : ℂ}

private theorem inverse_present (hp : SplitPair r A B) (hz : z ≠ 0)
    (hg : z ^ 5 ≠ 1) (hc : pairCount A B z = 1) : 0 < pairCount A B z⁻¹ := by
  by_contra! h
  let ω := Boundary.root 5
  have hω := Boundary.root_primitive 5 (by decide)
  have hw : z * ω ≠ 0 := mul_ne_zero hz (hω.ne_zero (by decide))
  have he : z ^ 5 = (z * ω) ^ 5 := by
    rw [mul_pow, show ω ^ 5 = 1 from hω.pow_eq_one, mul_one]
  have hn : (z⁻¹) ^ 5 ≠ 1 := by rw [inv_pow, Ne, inv_eq_one]; exact hg
  have hi := hp.same_count hn (w := (z * ω)⁻¹) (by rw [inv_pow, inv_pow, he])
  have h₀ : pairCount A B z⁻¹ = 0 := by omega
  have h₁ : pairCount A B (z * ω)⁻¹ = 0 := hi.symm.trans h₀
  have hm := hp.moment_balance hz hw hg he
  rw [signed_moment_eq, signed_moment_eq, pair_moment_zero h₀, pair_moment_zero h₁,
    sub_zero, sub_zero] at hm
  have hs := hp.moment_injective hg hc he hm
  exact hω.ne_one (by decide) (mul_left_cancel₀ hz (hs.symm.trans (mul_one z).symm))

private theorem not_minus_one (hp : SplitPair r A B) (hc : pairCount A B z = 1)
    (hg : z ^ 5 ≠ 1) (he : z ^ 5 = -1) : False := by
  let ω := Boundary.root 5
  have hω := Boundary.root_primitive 5 (by decide)
  have hn : -ω ≠ 0 := neg_ne_zero.mpr (hω.ne_zero (by decide))
  have h₀ : (-ω) ^ 5 = (-1 : ℂ) := by
    rw [(by decide : Odd 5).neg_pow, show ω ^ 5 = 1 from hω.pow_eq_one]
  have h₁ : (-ω) ^ 5 ≠ 1 := by rw [h₀, ← he]; exact hg
  have h₂ : (-ω) ^ 5 = ((-ω)⁻¹) ^ 5 := by rw [inv_pow, h₀, inv_neg, inv_one]
  have h₃ : (-ω) ^ 5 = (-1 : ℂ) ^ 5 := by rw [h₀, (by decide : Odd 5).neg_pow, one_pow]
  have hm := hp.moment_balance hn (neg_ne_zero.mpr one_ne_zero) h₁ h₃
  rw [signed_moment_eq, signed_moment_eq, show (-1 : ℂ)⁻¹ = -1 by rw [inv_neg, inv_one],
    sub_self,
    sub_eq_zero] at hm
  have hw := (hp.same_count hg (he.trans h₀.symm)).symm.trans hc
  have hi := hp.moment_injective h₁ hw h₂ hm
  have hs : ω ^ 2 = ω ^ 0 := by
    rw [pow_zero, ← neg_sq, sq, mul_eq_one_iff_eq_inv₀ hn]
    exact hi
  exact (by decide : (2 : ℕ) ≠ 0)
    (hω.pow_inj (by decide : 2 < 5) (by decide : 0 < 5) hs)

/-- If a letter on a nonidentity label occurs exactly once in the two
physical rows, its inverse occurs and has a different label. -/
theorem SplitPair.inverse_label (hp : SplitPair r A B) (hz : z ≠ 0)
    (hg : z ^ 5 ≠ 1) (hc : pairCount A B z = 1) :
    0 < pairCount A B z⁻¹ ∧ z ^ 5 ≠ (z⁻¹) ^ 5 := by
  refine ⟨inverse_present hp hz hg hc, fun he => ?_⟩
  rw [inv_pow] at he
  have h₂ : (z ^ 5) ^ 2 = 1 := by
    rw [sq, mul_eq_one_iff_eq_inv₀ (pow_ne_zero _ hz)]
    exact he
  exact not_minus_one hp hc hg ((sq_eq_one_iff.mp h₂).resolve_left hg)

end ConductorDescent
