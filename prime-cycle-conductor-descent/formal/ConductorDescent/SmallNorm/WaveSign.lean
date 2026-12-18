module

public import ConductorDescent.SmallNorm.WaveSource
public import ConductorDescent.SmallNorm.Pentads
import ConductorDescent.SmallNorm.OddWaves
import ConductorDescent.SmallNorm.CyclotomicResidues
import ConductorDescent.Applications.ProjectedEnergy

/-!
# Strict positivity at the sign of the quotient

The sum on one side cannot be half the full sum of a powered
row. Multiplication by the conjugate of the full sum would make
one half an integral sum of roots. Thus the energy at the sign
is positive even before we increase the diagonal to twice the
prime.
-/

public section

namespace ConductorDescent.SmallNorm.Time.Ten.Wave

open Boundary Finset ConductorDescent.Interval

universe u

variable {k q : ℕ} {G : Type u} [Group G] [Fintype G] {A B L : G → ℂ} {s : G → Bool}

/-- Sign of a two-class partition. -/
@[expose]
noncomputable def color (s : G → Bool) (x : G) : ℂ := if s x then 1 else -1

private theorem sum_color (h : Sides s) : ∑ x, color s x = 0 := by
  have point (x : G) : color s x = ((if s x then 1 else 0 : ℕ) : ℂ) -
      ((if s x then 0 else 1 : ℕ) : ℂ) := by
    simp only [color]
    split <;> norm_num
  simp only [point, sum_sub_distrib, ← Nat.cast_sum, h.halves.1, h.halves.2, sub_self]

private theorem sign_energy (h : Sides s) (U : G → ℂ) :
    ∑ t, color s t * autocorrelation U t = ((‖∑ x, color s x * U x‖ ^ 2 : ℝ) : ℂ) := by
  rw [← norm_sq, star_sum, sum_mul]
  simp only [autocorrelation, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  rw [← Equiv.sum_comp (Equiv.mulLeft x) (fun y => color s x * U x * star (color s y * U y))]
  apply sum_congr rfl
  intro t _
  simp only [Equiv.coe_mulLeft, star_mul', color]
  have point (a b c : Bool) (same : a = b ↔ c = true) :
      (if c then 1 else -1) * (U x * star (U (x * t))) =
        (if a then 1 else -1) * U x * (star (if b then (1 : ℂ) else -1) * star (U (x * t))) := by
    cases a <;> cases b <;> cases c <;> simp at same ⊢
  exact point _ _ _ (h.same _ _)

omit [Group G] in
private theorem nonzero (hk : 0 < k) (row : IsRow k A) (unit : ‖rowSum A‖ = 1)
    (s : G → Bool) : (∑ x, color s x * A x) ≠ 0 := by
  intro bad
  let T := ∑ x, if s x then A x else 0
  have e : 2 * T - rowSum A = 0 := by
    rw [← bad]
    simp only [T, rowSum, mul_sum, ← sum_sub_distrib]
    apply sum_congr rfl
    intro x _
    simp only [color]
    split <;> ring
  have mem : T ∈ AddSubgroup.closure (roots k) := by
    apply sum_mem
    intro x _
    split
    · exact AddSubgroup.subset_closure (row x)
    exact zero_mem _
  have total : rowSum A ∈ AddSubgroup.closure (roots k) :=
    sum_mem fun x _ => AddSubgroup.subset_closure (row x)
  apply no_half hk (span_mul mem (span_star total))
  rw [← mul_assoc, sub_eq_zero.mp e, norm_sq, unit, one_pow, Complex.ofReal_one]

theorem diag (ho : Odd k) (size : Fintype.card G = 10) (row : IsRow k A) :
    autocorrelation A 1 = 10 := by
  simp only [autocorrelation, mul_one, fun x => mul_star ho (row x), sum_const,
    card_univ, size, nsmul_eq_mul]
  norm_num

theorem Source.sign (h : Source k q A B L) (sides : Sides s) :
    0 < 2 + (∑ t, color s t * L t).re := by
  classical
  let U (x : G) := A x ^ q
  let V (x : G) := B x ^ q
  have first : IsRow k U := fun x => letter_pow (h.pair.1 x)
  have second : IsRow k V := fun x => letter_pow (h.pair.2.1 x)
  have pos := sq_pos_of_pos (norm_pos_iff.mpr (nonzero h.odd.pos first h.first_unit s))
  have eq (t : G) : autocorrelation U t + autocorrelation V t + 2 =
      (if t = 1 then 22 else 0) + (q : ℂ) * L t := by
    split
    · subst t
      rw [diag h.odd h.size first, diag h.odd h.size second, h.zero]
      norm_num
    rw [zero_add, ← h.formula _ ‹t ≠ 1›, powered_lag]
  have hs := sum_congr (s₁ := univ) rfl (fun t _ => congrArg (color s t * ·) (eq t))
  simp only [mul_add, sum_add_distrib, sign_energy sides, ← sum_mul, sum_color sides, zero_mul,
    add_zero, mul_ite, sum_ite_eq', mem_univ, ite_true, mul_zero, mul_left_comm (color s _) (q : ℂ),
    ← mul_sum] at hs
  rw [show color s 1 = 1 by simp [color, sides.one], one_mul] at hs
  have real := congrArg Complex.re hs
  simp only [Complex.add_re, Complex.ofReal_re, Complex.re_ofNat, Complex.mul_re,
    Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero] at real
  have large : (11 : ℝ) ≤ q := by exact_mod_cast h.large
  by_contra! le
  nlinarith [sq_nonneg ‖∑ x, color s x * V x‖]

end ConductorDescent.SmallNorm.Time.Ten.Wave
