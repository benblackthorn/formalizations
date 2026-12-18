module

public import ConductorDescent.SmallNorm.FiveGram

/-!
# The three-point bound at diagonal two

Let a and b be the scaled inner products at distances one and two,
and set n = ‖a‖². Removing the component of a̅x + az along y gives
n² ≤ 2n + Re(a̅²b). When b has modulus one this implies n ≤ 3.
The fourth vector excludes equality.
-/

public section

namespace ConductorDescent.SmallNorm.Time.Ten.Wave

open Finset

universe u

variable {I : Type u} [Fintype I] {x y z w : I → ℂ} {s : ℝ} {a b : ℂ}

/-- The three-point inequality and the strict bound in the unit case. -/
@[expose]
def Bend (a b : ℂ) : Prop :=
  (‖a‖ ^ 2) ^ 2 ≤ 2 * ‖a‖ ^ 2 + ((star a) ^ 2 * b).re ∧
    (‖b‖ = 1 → ‖a‖ ^ 2 < 3)

private theorem indicator (u : ℂ) :
    ((2 * u.re : ℝ) : ℂ) = u + star u := (Complex.add_conj _).symm

private theorem residual (h : Chain x y z w s 2 a b) :
    let n := ‖a‖ ^ 2
    let r := star a • x + a • z - (n : ℂ) • y
    dotVec r r = ((s * (4 * n + 2 * ((star a) ^ 2 * b).re - 2 * n ^ 2) : ℝ) : ℂ) := by
  simp only [left_sub, right_sub, left_sum, right_sum, left_scaled, right_scaled,
    star_star, h.xx, h.yy, h.zz, h.xy, h.yz, h.xz, flip x y, flip y z, flip x z,
    star_mul', Nat.cast_ofNat]
  rw [Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_add, indicator]
  simp only [Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_pow, Complex.star_def,
    Complex.conj_ofReal, map_mul, map_pow, starRingEnd_self_apply]
  rw [← Complex.mul_conj']
  ring

omit [Fintype I] in
private theorem aligned (full : ‖b‖ = 1) (eq : ((star a) ^ 2 * b).re = ‖a‖ ^ 2) :
    a ^ 2 = ((‖a‖ ^ 2 : ℝ) : ℂ) * b := by
  let c := (star a) ^ 2 * b
  have unit : ‖c‖ = ‖a‖ ^ 2 := by simp [c, norm_pow, full]
  have real : c = ((‖a‖ ^ 2 : ℝ) : ℂ) := by
    have r : c.re = ‖a‖ ^ 2 := eq
    have h := Complex.normSq_eq_norm_sq c
    rw [Complex.normSq_apply, unit, r] at h
    apply Complex.ext
    · exact r
    rw [Complex.ofReal_im]
    nlinarith
  have next := congrArg star real
  simp only [c, star_mul', star_pow, star_star] at next
  have realStar : star (((‖a‖ ^ 2 : ℝ) : ℂ)) = ((‖a‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.star_def, Complex.conj_ofReal]
  rw [realStar] at next
  rw [← next, mul_assoc, mul_comm (star b),
    norm_sq, full]
  norm_num

theorem Chain.bend (h : Chain x y z w s 2 a b) : Bend a b := by
  let n := ‖a‖ ^ 2
  let r := star a • x + a • z - (n : ℂ) • y
  have mag : dotVec r r =
      ((s * (4 * n + 2 * ((star a) ^ 2 * b).re - 2 * n ^ 2) : ℝ) : ℂ) := residual h
  have nn := positive r
  rw [mag, Complex.ofReal_re] at nn
  have bound := nonneg_of_mul_nonneg_right nn h.pos
  refine ⟨by change n ^ 2 ≤ 2 * n + _; linarith, ?_⟩
  intro full
  change n < 3
  by_contra! large
  have lim : ((star a) ^ 2 * b).re ≤ n := by
    refine (Complex.re_le_norm _).trans_eq ?_
    simp [norm_pow, full, n]
  have top : ((star a) ^ 2 * b).re = n := by nlinarith [sq_nonneg (n - 3)]
  have three : n = 3 := by nlinarith
  have zero : dotVec r r = 0 := by rw [mag, top, three]; norm_num
  have miss := orthogonal r zero w
  simp only [r, left_sub, left_sum, left_scaled, h.xw, h.zw, h.yw] at miss
  have van : (star a) * star b = 0 := by
    apply mul_left_cancel₀ (show (s : ℂ) ≠ 0 by exact_mod_cast h.pos.ne')
    have same : a ^ 2 = (n : ℂ) * b := aligned full top
    linear_combination miss - s * same
  have nz : a ≠ 0 := by intro e; simp [n, e] at three
  have other : b ≠ 0 := by intro e; simp [e] at full
  exact (mul_ne_zero (star_ne_zero.mpr nz) (star_ne_zero.mpr other)) van

end ConductorDescent.SmallNorm.Time.Ten.Wave
