module

public import ConductorDescent.SmallNorm.WaveRoots
import ConductorDescent.Interval.PowerImages

/-!
# Testing two directions on the five-cycle

If exactly three sites in the two directions carry letters,
one direction has two and the other a singleton. Distinct letters
in the pair can be separated by a unit power. Equal letters violate
the strict three-point bound in the sum test.
With four letters forming a triangle and a pentagon up to
inversion, the fourth power conjugates only the fifth roots.
The two bounds averaged together are again incompatible.
-/

public section

namespace ConductorDescent.SmallNorm.Time.Ten.Wave

open Boundary

variable {k : ℕ} {x y z w a b c : ℂ}

/-- An active coefficient or a missing one. -/
@[expose]
def Term (k : ℕ) (x : ℂ) : Prop := x = 0 ∨ x ∈ roots k

/-- The bounds for the sums and differences in both directions
when the shift of order two is inactive. -/
@[expose]
def Tests (k : ℕ) (x y z w : ℂ) : Prop :=
  ∀ n : ℕ, n.Coprime k →
    Bend (x ^ n - y ^ n) (z ^ n - w ^ n) ∧ Bend (x ^ n + y ^ n) (z ^ n + w ^ n)

theorem turn_bend (h : Bend a (star b)) : Bend (star a) b := by
  have real : ((star (star a)) ^ 2 * b).re = ((star a) ^ 2 * star b).re := by
    rw [star_star]
    have eq : (star a) ^ 2 * star b = star (a ^ 2 * b) := by rw [star_mul', star_pow]
    rw [eq, Complex.star_def, Complex.conj_re]
  simpa only [Bend, real, norm_star] using h

theorem Bend.conjugate (h : Bend a b) : Bend (star a) (star b) :=
  turn_bend (by rw [star_star]; exact h)

theorem Tests.no_three (h : Tests k x y z w) (ho : Odd k)
    (hx : x ∈ roots k) (hy : y ∈ roots k)
    (single : z = 0 ∧ w ∈ roots k ∨ z ∈ roots k ∧ w = 0) : False := by
  by_cases e : x = y
  · have s := (h 1 (by simp)).2.2
    simp only [pow_one, e] at s
    have unit : ‖z + w‖ = 1 := by
      rcases single with ⟨rfl, hw⟩ | ⟨hz, rfl⟩
      · rw [zero_add, norm_one ho hw]
      rw [add_zero, norm_one ho hz]
    have small := s unit
    rw [← two_mul, norm_mul, norm_one ho hy] at small
    norm_num at small
  obtain ⟨n, hn, big, _⟩ := far_pair ho hx hy e
  have pos : n ≠ 0 := by
    intro zero
    rw [zero, pow_zero, pow_zero, sub_self, norm_zero] at big
    norm_num at big
  have unit : ‖z ^ n - w ^ n‖ = 1 := by
    rcases single with ⟨rfl, hw⟩ | ⟨hz, rfl⟩
    · rw [zero_pow pos, zero_sub, norm_neg, norm_pow, norm_one ho hw, one_pow]
    rw [zero_pow pos, sub_zero, norm_pow, norm_one ho hz, one_pow]
  exact big.not_gt ((h _ hn).1.2 unit)

private theorem averaged (hb : Bend a b) (hc : Bend a c) (small : ‖b + c‖ ≤ 3) :
    ‖a‖ ^ 2 ≤ 7 / 2 := by
  have lim := Complex.re_le_norm ((star a) ^ 2 * (b + c))
  rw [norm_mul, norm_pow, norm_star, mul_add, Complex.add_re] at lim
  have hi := lim.trans (mul_le_mul_of_nonneg_left small (sq_nonneg _))
  have hb' := hb.1
  have hc' := hc.1
  nlinarith [sq_nonneg (‖a‖ ^ 2 - 7 / 2)]

private theorem third_sum (hz : z ^ 3 = 1) (nz : z ≠ 1) (hw : w ^ 5 = 1) :
    ‖z - w + (star z - w)‖ ≤ 3 := by
  have z2 : z ^ 2 = star z := by
    apply mul_left_cancel₀ (letter_ne_zero (by decide : 3 ≠ 0) hz)
    rw [mul_star (by decide : Odd 3) hz, ← pow_succ']
    exact hz
  have eq : z + star z = -1 := by
    rw [← z2]
    apply mul_left_cancel₀ (sub_ne_zero.mpr nz)
    linear_combination hz
  rw [sub_add_sub_comm, eq]
  have low := norm_sub_le (-1 : ℂ) (w + w)
  have bound := norm_add_le w w
  rw [norm_one (by decide : Odd 5) hw] at bound
  norm_num at low
  linarith

theorem Tests.no_four (h : Tests k x y z w) (ho : Odd k) (dv : 3 ∣ k)
    (hx : x ∈ roots k) (hy : y ∈ roots k)
    (left : x ^ 5 = 1) (right : y ^ 5 = 1) (diff : x ≠ y)
    (other : (z ^ 3 = 1 ∧ z ≠ 1 ∧ w ^ 5 = 1) ∨ (w ^ 3 = 1 ∧ w ≠ 1 ∧ z ^ 5 = 1)) :
    False := by
  obtain ⟨n, hn, _, far⟩ := far_pair ho hx hy diff
  have h1 := (h n hn).1
  have h4 := (h (n * 4) (hn.mul_left (ho.coprime_two_left.pow_left 2))).1.conjugate
  have same {v : ℂ} (hv : v ^ 5 = 1) : star (v ^ (n * 4)) = v ^ n := by
    rw [pow_mul, star_four (letter_pow hv), star_star]
  have changed {v : ℂ} (hv : v ^ 3 = 1) : star (v ^ (n * 4)) = star (v ^ n) := by
    rw [pow_mul, show 4 = 3 + 1 from rfl, pow_add,
      show (v ^ n) ^ 3 = 1 from letter_pow hv, one_mul, pow_one]
  rw [star_sub, star_sub, same left, same right] at h4
  have nz {v : ℂ} (hv : v ^ 3 = 1) (ne : v ≠ 1) : v ^ n ≠ 1 := by
    intro eq
    have cop : n.Coprime 3 := hn.of_dvd_right dv
    exact ne (Interval.coprime_roots cop eq hv)
  apply (far left right).not_ge
  rcases other with ⟨hz, ne, hw⟩ | ⟨hw, ne, hz⟩
  · rw [changed hz, same hw] at h4
    exact averaged h1 h4 (third_sum (letter_pow hz) (nz hz ne) (letter_pow hw))
  rw [same hz, changed hw] at h4
  apply averaged h1 h4
  rw [← norm_neg, neg_add, neg_sub, neg_sub]
  exact third_sum (letter_pow hw) (nz hw ne) (letter_pow hz)

end ConductorDescent.SmallNorm.Time.Ten.Wave
