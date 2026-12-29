module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

public section

/-! The Fourier factor, with no primality condition on q. The input pair is
(c,d), the output pair is (a,b); the signed exponent is u(a-c)(d-b). -/

noncomputable section
namespace Butson.FourierLetter

variable {K : Type*} [Field K] {q : ℕ} [NeZero q]

/-- Raise the phase base to the least nonnegative representative of a residue. -/
@[expose] def tone (ξ : K) (x : ZMod q) : K := ξ ^ x.val

/-- Twisted Fourier Berezin action evaluated by the double sum over input coordinates. -/
@[expose] def letter (ξ : K) (u : (ZMod q)ˣ) (f : ZMod q → ZMod q → K) (a b : ZMod q) : K :=
  (q : K)⁻¹ * ∑ c : ZMod q, ∑ d : ZMod q,
    tone ξ ((u : ZMod q) * (a - c) * (d - b)) * f c d

theorem tone_add {ξ : K} (hz : IsPrimitiveRoot ξ q) (x y : ZMod q) :
    tone ξ (x + y) = tone ξ x * tone ξ y := by
  have hq := (hz.pow_eq_one_iff_dvd q).mpr (dvd_refl q)
  unfold tone
  rw [ZMod.val_add, ← pow_add]
  let n := x.val + y.val
  calc
    ξ ^ (n % q) = ξ ^ (n % q) * (ξ ^ q) ^ (n / q) := by rw [hq, one_pow, mul_one]
    _ = ξ ^ n := by rw [← pow_mul, ← pow_add, Nat.mod_add_div]

theorem tone_sum {ξ : K} (hz : IsPrimitiveRoot ξ q) (r : ZMod q) :
    (∑ d : ZMod q, tone ξ (r * d)) = if r = 0 then (q : K) else 0 := by
  by_cases hr : r = 0
  · subst r
    simp [tone, ZMod.val_zero, ZMod.card]
  rw [ite_eq_right hr]
  have hn : tone ξ r ≠ 1 := by
    intro hw
    have hd : q ∣ r.val := (hz.pow_eq_one_iff_dvd r.val).mp hw
    have hp : 0 < r.val := Nat.pos_of_ne_zero (fun h => hr ((ZMod.val_eq_zero r).mp h))
    exact (not_le_of_gt (ZMod.val_lt r)) (Nat.le_of_dvd hp hd)
  let shift : ZMod q ≃ ZMod q :=
    { toFun := fun x => x + 1
      invFun := fun x => x - 1
      left_inv := by intro x; simp
      right_inv := by intro x; simp }
  have hs : (∑ d : ZMod q, tone ξ (r * d)) * tone ξ r =
      ∑ d : ZMod q, tone ξ (r * d) := by
    rw [Finset.sum_mul]
    refine Fintype.sum_equiv shift _ _ ?_
    intro d
    change tone ξ (r * d) * tone ξ r = tone ξ (r * (d + 1))
    rw [mul_add, mul_one, tone_add hz]
  by_contra h
  exact hn (mul_left_cancel₀ h (hs.trans (mul_one _).symm))

end Butson.FourierLetter
end
