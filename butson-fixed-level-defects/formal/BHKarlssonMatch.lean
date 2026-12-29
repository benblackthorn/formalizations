module

public import BHKarlssonCell


public section

noncomputable section

namespace BHKarlsson

open scoped ComplexConjugate

/-- The denominator of the projective phase map. -/
@[expose] def den (a b z : ℂ) : ℂ := conj b ^ 2 - conj a ^ 2 * z

/-- The map on squared phases from one block. -/
@[expose] def move (a b z : ℂ) : ℂ := (a ^ 2 - b ^ 2 * z) / den a b z

/-- The identity that makes the four block equations consistent. -/
@[expose] def TraceMatch (a b c d : ℂ) : Prop :=
  a ^ 2 * conj c ^ 2 + c ^ 2 * conj a ^ 2 = b ^ 2 * conj d ^ 2 + d ^ 2 * conj b ^ 2

theorem Phase.square {z : ℂ} (h : Phase z) : Phase (z ^ 2) := by
  unfold Phase at h ⊢
  rw [map_pow, ← mul_pow, h, one_pow]

theorem Phase.of_square {z : ℂ} (h : Phase (z ^ 2)) : Phase z := by
  unfold Phase at h ⊢
  rw [map_pow, ← mul_pow] at h
  rcases sq_eq_one_iff.mp h with e | e
  · exact e
  · rw [Complex.mul_conj] at e
    have f := congrArg Complex.re e
    simp only [Complex.ofReal_re, Complex.neg_re, Complex.one_re] at f
    exact False.elim ((by linarith [Complex.normSq_nonneg z] : False))

theorem move_phase {a b z : ℂ} (h : Phase z) (ne : den a b z ≠ 0) :
    Phase (move a b z) := by
  have hz : z * conj z = 1 := h
  have e : a^2 - b^2*z = -z * conj (den a b z) := by
    simp only [den, map_sub, map_mul, map_pow, starRingEnd_self_apply]
    linear_combination -a^2 * hz
  unfold Phase move
  rw [e, map_div₀, map_mul, map_neg, starRingEnd_self_apply, div_mul_div_comm]
  apply (div_eq_iff (mul_ne_zero ne (map_ne_zero_iff _ (starRingEnd ℂ).injective |>.mpr ne))).mpr
  linear_combination den a b z * conj (den a b z) * hz

theorem match_move {a b x y : ℂ} (ne : den a b (x ^ 2) ≠ 0)
    (hy : y ^ 2 = move a b (x ^ 2)) : Compatible a b x y :=
  (eq_div_iff ne).mp hy

theorem match_inverse {a b x y : ℂ} (ne : den a (conj b) (y ^ 2) ≠ 0)
    (hx : x ^ 2 = move a (conj b) (y ^ 2)) : Compatible a b x y := by
  have e := match_move ne hx
  unfold Compatible at e ⊢
  rw [starRingEnd_self_apply] at e
  linear_combination e

private def cross (a b c d z t : ℂ) :=
  (a^2 - b^2*z) * den c d t - (c^2 - d^2*t) * den a b z

private theorem symmetric {a b c d : ℂ} (h : TraceMatch a b c d) (z t : ℂ) :
    cross a b c d z t = cross a b c d t z := by
  unfold cross den
  unfold TraceMatch at h
  linear_combination (z-t)*h

theorem close_match {a b c d x u y v : ℂ} (h : TraceMatch a b c d)
    (ne : den c d (x^2) ≠ 0) (hxy : Compatible a b x y) (huy : Compatible c d u y)
    (hxv : Compatible c d x v) : Compatible a b u v := by
  have pair : cross a b c d (x^2) (u^2) = 0 := by
    unfold cross den
    rw [← hxy, ← huy]
    ring
  rw [symmetric h] at pair
  unfold cross den at pair
  rw [← hxv] at pair
  apply mul_right_cancel₀ ne
  unfold den
  linear_combination -pair

end BHKarlsson
end
