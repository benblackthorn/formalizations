module

public import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Four successive vertices of a five-cycle

We use unnormalized vectors and keep the common scale in the
Gram identities. The first two rows give the usual two-point
bound. At equality the third and fourth rows fix the second
coefficient and the fifth power of the first.
-/

public section

namespace ConductorDescent.SmallNorm.Time.Ten.Wave

open Finset

universe u

variable {I : Type u} [Fintype I]

/-- Finite Hermitian product, linear in the first variable. -/
@[expose]
noncomputable def dotVec (x y : I → ℂ) : ℂ := ∑ i, x i * star (y i)

theorem flip (x y : I → ℂ) : dotVec y x = star (dotVec x y) := by
  simp [dotVec, star_sum, star_mul]

theorem left_sum (x y z : I → ℂ) : dotVec (x + y) z = dotVec x z + dotVec y z := by
  simp [dotVec, add_mul, sum_add_distrib]

theorem right_sum (x y z : I → ℂ) : dotVec x (y + z) = dotVec x y + dotVec x z := by
  simp [dotVec, mul_add, sum_add_distrib]

theorem left_sub (x y z : I → ℂ) : dotVec (x - y) z = dotVec x z - dotVec y z := by
  simp [dotVec, sub_mul, sum_sub_distrib]

theorem right_sub (x y z : I → ℂ) : dotVec x (y - z) = dotVec x y - dotVec x z := by
  simp [dotVec, mul_sub, sum_sub_distrib]

theorem left_scaled (c : ℂ) (x y : I → ℂ) : dotVec (c • x) y = c * dotVec x y := by
  simp [dotVec, mul_assoc, mul_sum]

theorem right_scaled (c : ℂ) (x y : I → ℂ) : dotVec x (c • y) = star c * dotVec x y := by
  simp only [dotVec, Pi.smul_apply, smul_eq_mul, star_mul', mul_sum, mul_left_comm (x _)]

theorem norm_sq (a : ℂ) : a * star a = (‖a‖ ^ 2 : ℝ) := by
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]

theorem positive (x : I → ℂ) : 0 ≤ (dotVec x x).re := by
  simp only [dotVec, Complex.re_sum, norm_sq, Complex.ofReal_re]
  exact sum_nonneg fun _ _ => sq_nonneg _

theorem orthogonal (x : I → ℂ) (zero : dotVec x x = 0) (y : I → ℂ) : dotVec x y = 0 := by
  have eq := congrArg Complex.re zero
  simp only [dotVec, Complex.re_sum, norm_sq, Complex.ofReal_re, Complex.zero_re] at eq
  have vanish (i : I) : x i = 0 := by
    have val := (sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp eq i (mem_univ _)
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp val)
  simp [dotVec, vanish]

/-- Gram data at four consecutive sites, with a common scale. -/
structure Chain (x y z w : I → ℂ) (s : ℝ) (d : ℕ) (a b : ℂ) : Prop where
  pos : 0 < s
  xx : dotVec x x = (s : ℂ) * d
  yy : dotVec y y = (s : ℂ) * d
  zz : dotVec z z = (s : ℂ) * d
  xy : dotVec x y = s * a
  yz : dotVec y z = s * a
  zw : dotVec z w = s * a
  xz : dotVec x z = s * b
  yw : dotVec y w = s * b
  xw : dotVec x w = s * star b

variable {x y z w : I → ℂ} {s : ℝ} {a b : ℂ}

/-- At diagonal one, saturation forces the powers of a fifth root. -/
@[expose]
def Tight (a b : ℂ) : Prop :=
  ‖a‖ ≤ 1 ∧ (‖a‖ = 1 → b = a ^ 2 ∧ a ^ 5 = 1)

theorem Chain.tight (h : Chain x y z w s 1 a b) : Tight a b := by
  let r := y - star a • x
  have mag : dotVec r r = ((s * (1 - ‖a‖ ^ 2) : ℝ) : ℂ) := by
    simp only [r, left_sub, left_scaled, right_sub, right_scaled, star_star, h.xx, h.yy,
      h.xy, flip x y, star_mul', Nat.cast_one]
    rw [Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_one, ← norm_sq]
    simp only [Complex.star_def, Complex.conj_ofReal]
    ring
  constructor
  · have nn := positive r
    rw [mag, Complex.ofReal_re] at nn
    have := nonneg_of_mul_nonneg_right nn h.pos
    nlinarith
  intro full
  have zero : dotVec r r = 0 := by rw [mag, full]; norm_num
  have s0 : (s : ℂ) ≠ 0 := by exact_mod_cast h.pos.ne'
  have first : a = star a * b := by
    have eq := orthogonal r zero z
    rw [show r = y - star a • x from rfl, left_sub, left_scaled, h.yz, h.xz] at eq
    apply mul_left_cancel₀ s0
    linear_combination eq
  have next : b = star a * star b := by
    have eq := orthogonal r zero w
    rw [show r = y - star a • x from rfl, left_sub, left_scaled, h.yw, h.xw] at eq
    apply mul_left_cancel₀ s0
    linear_combination eq
  have unit : a * star a = 1 := by rw [norm_sq, full]; norm_num
  have fixed : b = a ^ 2 := by linear_combination -a * first - b * unit
  have inv : a * b = star b := by linear_combination a * next + star b * unit
  have bb : b * star b = 1 := by rw [norm_sq, fixed, norm_pow, full]; norm_num
  refine ⟨fixed, ?_⟩
  rw [← show a * b * b = a ^ 5 by rw [fixed]; ring, inv, mul_comm, bb]

end ConductorDescent.SmallNorm.Time.Ten.Wave
