module

public import Cyc22EraseFourRail

public section

noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Four.ThirtyOne.Sound
open scoped BigOperators Classical
open Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Four.Frame
open Chi

variable {q : ℂ} {w : MapKey} {p : LayerPair} {z : Line}

/-- Elevenfold multiple of the line function. -/
@[expose] def amplified (z : Line) : Line := fun i => 11 * z i

theorem plus_long (hq : IsPrimitiveRoot q 22) (h : PairData q w p z)
    (x : Frame.K) (a : x ∉ (row true).1) :
    ft q w (backX q w z) (fld x) + ft q w (amplified z) (fld x) = 0 := by
  have char : ∀ t : Frame.K, t ∉ (row true).1 → t = 0 ∨ chi (fld t) = -1 := by decide
  have d : ft q w (amplified z) (fld x) = 11 * ft q w z (fld x) := by
    simp only [ft, amplified, Finset.mul_sum, mul_assoc]
  rw [d, backX, ft_back hq]
  rcases char x a with hx | hx
  · subst x
    change 11 * (X 0 * ft q w z 0) + 11 * ft q w z 0 = 0
    simp [h.origin]
  · have ex : X (fld x) = -1 := by simp [X, hx]
    rw [ex]
    ring

theorem plus_short (hq : IsPrimitiveRoot q 22) (h : PairData q w p z)
    (x : Frame.K) (a : x ∈ (row true).2 ∨ x = 1) :
    ft q w (backX q w z) (fld x) - ft q w (amplified z) (fld x) = 0 := by
  have char : ∀ t : Frame.K, t ∈ (row true).2 ∨ t = 1 → t = 0 ∨ chi (fld t) = 1 := by decide
  have d : ft q w (amplified z) (fld x) = 11 * ft q w z (fld x) := by
    simp only [ft, amplified, Finset.mul_sum, mul_assoc]
  rw [d, backX, ft_back hq]
  rcases char x a with hx | hx
  · subst x
    change 11 * (X 0 * ft q w z 0) - 11 * ft q w z 0 = 0
    simp [h.origin]
  · have ex : X (fld x) = 1 := by simp [X, hx]
    rw [ex, one_mul, sub_self]

/-- Reflected transform multiplied by one minus the quadratic character. -/
@[expose] def leftLong (q : ℂ) (w : MapKey) (z : Line) : Line := fun x =>
  (1 - X (1-x)) * ft q w z (1-x)

/-- Reflected transform multiplied by one plus the quadratic character. -/
@[expose] def leftShort (q : ℂ) (w : MapKey) (z : Line) : Line := fun x =>
  (1 + X (1-x)) * ft q w z (1-x)

theorem minus_long (h : PairData q w p z) (x : Frame.K) (a : x ∈ (row false).1 ∨ x = 0) :
    leftLong q w z (fld x) = 0 := by
  have char : ∀ t : Frame.K, t ∈ (row false).1 ∨ t = 0 →
      1 - fld t = 0 ∨ chi (1 - fld t) = 1 := by decide
  rcases char x a with hx | hx
  · simp [leftLong, hx, h.origin]
  · simp [leftLong, X, hx]

theorem minus_short (h : PairData q w p z) (x : Frame.K) (a : x ∉ (row false).2) :
    leftShort q w z (fld x) = 0 := by
  have char : ∀ t : Frame.K, t ∉ (row false).2 →
      1 - fld t = 0 ∨ chi (1 - fld t) = -1 := by decide
  rcases char x a with hx | hx
  · simp [leftShort, hx, h.origin]
  · simp [leftShort, X, hx]

/-- Involution exchanging a field coordinate with one minus that coordinate. -/
@[expose] def reflect : F ≃ F where
  toFun x := 1-x
  invFun x := 1-x
  left_inv _ := sub_sub_cancel _ _
  right_inv _ := sub_sub_cancel _ _

theorem reflected (hq : IsPrimitiveRoot q 22) (w : MapKey) (u : Line) (i : F) :
    ft q w (fun x => u (1-x)) i = wave q w i * back q w u i := by
  calc
    _ = ∑ t : F, u t * wave q w (i*(1-t)) := by
      have e := Equiv.sum_comp reflect (fun x => u (1-x) * wave q w (i*x))
      change (∑ t : F, u (1-(1-t)) * wave q w (i*(1-t))) = _ at e
      simpa only [ft, sub_sub_cancel] using e.symm
    _ = _ := by
      rw [back, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro t _
      rw [show i*(1-t) = i + t*(-i) by ring, wave_add hq]
      ring

theorem left_sum (hq : IsPrimitiveRoot q 22) (w : MapKey) (z : Line) (i : F) :
    ft q w (leftLong q w z) i + ft q w (leftShort q w z) i =
      2 * (wave q w i * (11 * z i)) := by
  calc
    _ = 2 * ft q w (fun x => ft q w z (1-x)) i := by
      simp only [ft, leftLong, leftShort]
      rw [← Finset.sum_add_distrib]
      conv_rhs => rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro t _
      ring
    _ = _ := by rw [reflected hq w (ft q w z), back_ft hq]

theorem left_diff (hq : IsPrimitiveRoot q 22) (w : MapKey) (z : Line) (i : F) :
    ft q w (leftLong q w z) i - ft q w (leftShort q w z) i =
      -2 * (wave q w i * backX q w z i) := by
  calc
    _ = -2 * ft q w (fun x => X (1-x) * ft q w z (1-x)) i := by
      simp only [ft, leftLong, leftShort]
      rw [← Finset.sum_sub_distrib]
      conv_rhs => rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro t _
      ring
    _ = _ := by rw [reflected hq w (fun t => X t * ft q w z t), backX]

theorem left_nonzero (hq : IsPrimitiveRoot q 22) (h : PairData q w p z) :
    ∃ t : F, leftLong q w z t ≠ 0 ∨ leftShort q w z t ≠ 0 := by
  by_contra bad
  have a : leftLong q w z = fun _ => 0 := by
    funext t
    by_contra no
    exact bad ⟨t, Or.inl no⟩
  have b : leftShort q w z = fun _ => 0 := by
    funext t
    by_contra no
    exact bad ⟨t, Or.inr no⟩
  obtain ⟨u, _, hu⟩ := h.active
  have nz : wave q w (fld u) ≠ 0 := by
    intro e
    have one := wave_add hq w (-(fld u)) (fld u)
    rw [neg_add_cancel, wave_zero, e, mul_zero] at one
    exact one_ne_zero one
  have e := left_sum hq w z (fld u)
  rw [a, b, hu] at e
  simp only [ft, zero_mul, Finset.sum_const_zero, zero_add] at e
  exact (mul_ne_zero two_ne_zero (mul_ne_zero nz (by norm_num : (11 : ℂ) * 1 ≠ 0))) e.symm

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Four.ThirtyOne.Sound
end
