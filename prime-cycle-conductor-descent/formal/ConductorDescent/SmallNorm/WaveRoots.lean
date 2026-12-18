module

public import ConductorDescent.SmallNorm.FiveBend
public import ConductorDescent.Boundary.Roots
import ConductorDescent.Interval.PowerImages
import Mathlib.Tactic.Linarith

/-!
# Separating two odd-order roots by an allowed power

At a minimum of the real part over the unit powers, squaring
cannot decrease it. Thus the real part is at most minus one half.
For a nontrivial fifth root the quadratic equation improves this
to a strict bound of minus three quarters.
-/

public section

namespace ConductorDescent.SmallNorm.Time.Ten.Wave

open Boundary Finset ConductorDescent.Interval

variable {k : ℕ} {x y z : ℂ}

theorem norm_one (ho : Odd k) (hz : z ∈ roots k) : ‖z‖ = 1 :=
  Complex.norm_eq_one_of_pow_eq_one hz ho.pos.ne'

theorem mul_star (ho : Odd k) (hz : z ∈ roots k) : z * star z = 1 :=
  (norm_sq z).trans (by rw [norm_one ho hz]; norm_num)

private theorem square_real (unit : ‖z‖ = 1) : (z ^ 2).re = 2 * z.re ^ 2 - 1 := by
  have eq := Complex.normSq_eq_norm_sq z
  rw [Complex.normSq_apply, unit] at eq
  rw [sq, Complex.mul_re]
  nlinarith

theorem star_four (hz : z ^ 5 = 1) : z ^ 4 = star z := by
  have nz := letter_ne_zero (by decide : 5 ≠ 0) hz
  rw [star_eq_inv (by decide : 5 ≠ 0) hz]
  apply mul_right_cancel₀ nz
  rw [inv_mul_cancel₀ nz, ← pow_succ]
  exact hz

theorem fifth_real (hz : z ^ 5 = 1) (ne : z ≠ 1) : 4 * z.re ^ 2 + 2 * z.re = 1 := by
  have eq : 1 + z + z ^ 2 + z ^ 3 + z ^ 4 = 0 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr ne)
    linear_combination hz
  have three : z ^ 3 = star (z ^ 2) := by
    rw [star_pow, ← star_four hz]
    calc
      _ = z ^ 3 * z ^ 5 := by rw [hz, mul_one]
      _ = _ := by ring
  rw [three, star_four hz] at eq
  have real := congrArg Complex.re eq
  simp only [Complex.add_re, Complex.one_re, Complex.zero_re, Complex.star_def,
    Complex.conj_re] at real
  rw [square_real (norm_one (by decide : Odd 5) hz)] at real
  linarith

private theorem far (ho : Odd k) (hz : z ∈ roots k) (diff : z ≠ 1) :
    ∃ n : ℕ, n.Coprime k ∧ z ^ n ≠ 1 ∧ 2 * (z ^ n).re ≤ -1 := by
  classical
  let : NeZero k := ⟨ho.pos.ne'⟩
  let S := (range k).image fun i => root k ^ i
  let T := S.filter fun a => ∃ n : ℕ, n.Coprime k ∧ z ^ n = a
  have hit (n : ℕ) (cop : n.Coprime k) : z ^ n ∈ T := by
    obtain ⟨i, hi, eq⟩ := (root_primitive k ho.pos.ne').eq_pow_of_pow_eq_one
      (show (z ^ n) ^ k = 1 from letter_pow hz)
    exact mem_filter.mpr ⟨mem_image.mpr ⟨i, mem_range.mpr hi, eq⟩, n, cop, rfl⟩
  obtain ⟨a, ha, low⟩ := exists_min_image T Complex.re ⟨_, hit 1 (by simp)⟩
  obtain ⟨n, cop, rfl⟩ := (mem_filter.mp ha).2
  have ne : z ^ n ≠ 1 := fun e => diff (coprime_roots cop e hz)
  have unit : ‖z ^ n‖ = 1 := by rw [norm_pow, norm_one ho hz, one_pow]
  have bound : (z ^ n).re < 1 := by
    refine lt_of_le_of_ne ((Complex.re_le_norm _).trans_eq unit) fun e => ne ?_
    have v := Complex.normSq_eq_norm_sq (z ^ n)
    rw [Complex.normSq_apply, unit, e] at v
    apply Complex.ext
    · exact e
    rw [Complex.one_im]
    nlinarith
  have next := low _ (hit (n * 2) (cop.mul_left ho.coprime_two_left))
  rw [pow_mul, square_real unit] at next
  refine ⟨n, cop, ne, ?_⟩
  nlinarith

theorem far_pair (ho : Odd k) (hx : x ∈ roots k) (hy : y ∈ roots k) (ne : x ≠ y) :
    ∃ n : ℕ, n.Coprime k ∧ 3 ≤ ‖x ^ n - y ^ n‖ ^ 2 ∧
      (x ^ 5 = 1 → y ^ 5 = 1 → 7 / 2 < ‖x ^ n - y ^ n‖ ^ 2) := by
  have diff : x * star y ≠ 1 := by
    rw [Ne, star_eq_inv ho.pos.ne' hy, ← div_eq_mul_inv,
      div_eq_one_iff_eq (letter_ne_zero ho.pos.ne' hy)]
    exact ne
  obtain ⟨n, cop, nontrivial, low⟩ := far ho (letter_product_star hx hy) diff
  have eq : ‖x ^ n - y ^ n‖ ^ 2 = 2 - 2 * ((x * star y) ^ n).re := by
    rw [Complex.sq_norm, Complex.normSq_sub, Complex.normSq_eq_norm_sq,
      Complex.normSq_eq_norm_sq, norm_pow, norm_pow, norm_one ho hx, norm_one ho hy,
      mul_pow, ← star_pow, Complex.star_def]
    norm_num
  refine ⟨n, cop, by linarith, fun x5 y5 => ?_⟩
  have five : ((x * star y) ^ n) ^ 5 = 1 := letter_pow (letter_product_star x5 y5)
  have f := fifth_real five nontrivial
  by_contra! bad
  have left : 0 ≤ ((x * star y) ^ n).re + 3 / 4 := by linarith
  have right : ((x * star y) ^ n).re + 1 / 2 ≤ 0 := by linarith
  nlinarith [mul_nonpos_of_nonneg_of_nonpos left right]

end ConductorDescent.SmallNorm.Time.Ten.Wave
