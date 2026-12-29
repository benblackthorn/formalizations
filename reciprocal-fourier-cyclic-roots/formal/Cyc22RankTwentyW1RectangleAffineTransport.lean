module

public import Cyc22PrimeInterpolation
public import Cyc22RankTwentyW1RectangleKernel
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

public section

/-! Transposition replaces T by 1−T. The original root stays in the original equation, and the
normalized equation uses its explicitly primitive d-th power. No count comparison, signs, actual
rank, or enumeration. -/

noncomputable section
open scoped BigOperators

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

attribute [local instance] Legendre.Kary.Signed.C22PrimeNewton.primeFact

/-- Minority set reflected by subtracting each residue from one. -/
@[expose] def c22RankTwentyW1ReflectedMinority (T : Finset (ZMod 11)) : Finset (ZMod 11) :=
  T.image (fun t => 1-t)

theorem c22RankTwentyW1_kernel_reflected_transpose (ζ : ℂ)
    (T : Finset (ZMod 11)) (x j : ZMod 11) :
    c22RankTwentyW1RectangleKernel ζ (c22RankTwentyW1ReflectedMinority T) j x =
      c22RankTwentyW1RectangleKernel ζ T x j := by
  have hinj : Set.InjOn (fun t : ZMod 11 => 1-t) (T : Set (ZMod 11)) := by
    intro u _ v _ huv
    calc
      u = 1 - (1-u) := by ring
      _ = 1 - (1-v) := congrArg (fun a : ZMod 11 => 1-a) huv
      _ = v := by ring
  unfold c22RankTwentyW1RectangleKernel c22RankTwentyW1ReflectedMinority
  rw [Finset.sum_image hinj]
  apply Finset.sum_congr rfl
  intro t _
  rw [show (1-t)*x - ((1-t)-1)*j = t*j - (t-1)*x by ring]

theorem c22RankTwentyW1_additiveRectangle_reflected_transpose
    (ζ : ℂ) (T C B : Finset (ZMod 11))
    (h : C22RankTwentyW1AdditiveRectangle ζ T C B) :
    C22RankTwentyW1AdditiveRectangle ζ (c22RankTwentyW1ReflectedMinority T) B C := by
  intro x hx y hy j hj k hk
  simp only [c22RankTwentyW1_kernel_reflected_transpose]
  let H := c22RankTwentyW1RectangleKernel ζ T
  change H j x - H j y = H k x - H k y
  calc
    _ = (H j x - H k x) - (H j y - H k y) + (H k x - H k y) := by ring
    _ = _ := by rw [show H j x - H k x = H j y - H k y from h j hj k hk x hx y hy,
                    sub_self, zero_add]

private theorem c22RankTwentyW1_pow_affine (ζ : ℂ) (hζ : IsPrimitiveRoot ζ 11)
    (c d a : ZMod 11) :
    ζ ^ (c+d*a).val = ζ ^ c.val * (ζ ^ d.val) ^ a.val := by
  have hmod (n : ℕ) : ζ^(n % 11) = ζ^n := by
    simpa only [← hζ.eq_orderOf] using pow_mod_orderOf ζ n
  rw [ZMod.val_add, hmod, pow_add, ZMod.val_mul, hmod, pow_mul]

theorem c22RankTwentyW1_kernel_affine (ζ : ℂ) (hζ : IsPrimitiveRoot ζ 11)
    (T : Finset (ZMod 11)) (c d x j : ZMod 11) :
    c22RankTwentyW1RectangleKernel ζ T (c+d*x) (c+d*j) =
      ζ ^ c.val * c22RankTwentyW1RectangleKernel (ζ ^ d.val) T x j := by
  unfold c22RankTwentyW1RectangleKernel
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro t _
  rw [show t*(c+d*j) - (t-1)*(c+d*x) = c+d*(t*j-(t-1)*x) by ring,
    c22RankTwentyW1_pow_affine ζ hζ]

theorem c22RankTwentyW1_primitive_affine_root (ζ : ℂ) (hζ : IsPrimitiveRoot ζ 11)
    (d : ZMod 11) (hd : d ≠ 0) : IsPrimitiveRoot (ζ ^ d.val) 11 := by
  have hval : 0 < d.val := Nat.pos_of_ne_zero (fun h => hd ((ZMod.val_eq_zero d).mp h))
  have hndvd : ¬ 11 ∣ d.val := fun h => (not_le_of_gt (ZMod.val_lt d)) (Nat.le_of_dvd hval h)
  have hprime : Nat.Prime 11 := Fact.out
  exact hζ.pow_of_coprime d.val ((hprime.coprime_iff_not_dvd.mpr hndvd).symm)

/-- From normalized time to original time; the inverse is (z−c)/d. -/
@[expose] def c22RankTwentyW1TimeAffineEquiv (c d : ZMod 11) (hd : d ≠ 0) :
    ZMod 11 ≃ ZMod 11 where
  toFun z := c+d*z
  invFun z := (z-c)/d
  left_inv z := by
    change (c+d*z-c)/d = z
    exact div_eq_of_eq_mul hd (by ring)
  right_inv z := by
    change c+d*((z-c)/d) = z
    rw [mul_comm d, div_mul_cancel₀ _ hd]; ring

theorem c22RankTwentyW1_additiveRectangle_normalize
    (ζ : ℂ) (hζ : IsPrimitiveRoot ζ 11) (T C B : Finset (ZMod 11))
    (c d : ZMod 11) (hd : d ≠ 0)
    (h : C22RankTwentyW1AdditiveRectangle ζ T C B) :
    C22RankTwentyW1AdditiveRectangle (ζ ^ d.val) T
      (C.image (c22RankTwentyW1TimeAffineEquiv c d hd).symm)
      (B.image (c22RankTwentyW1TimeAffineEquiv c d hd).symm) := by
  let e := c22RankTwentyW1TimeAffineEquiv c d hd
  have hback (R : Finset (ZMod 11)) (z : ZMod 11) (hz : z ∈ R.image e.symm) : e z ∈ R := by
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hz
    simpa only [Equiv.apply_symm_apply] using hu
  intro x hx y hy j hj k hk
  have hh := h (e x) (hback C x hx) (e y) (hback C y hy)
    (e j) (hback B j hj) (e k) (hback B k hk)
  have map_e (v : ZMod 11) : e v = c+d*v := rfl
  simp only [map_e, c22RankTwentyW1_kernel_affine ζ hζ,
    ← mul_sub] at hh
  exact mul_left_cancel₀ (pow_ne_zero _ (hζ.ne_zero (by decide : (11 : ℕ) ≠ 0))) hh

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

end
