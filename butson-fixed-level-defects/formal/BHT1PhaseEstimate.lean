module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.Order.GroupWithZero.Basic


public section

/- The two phase estimates are hypotheses of the pointwise comparison.
   The bound |z| ≤ 1 alone does not imply them. BHT1MomentEstimate
   integrates both moments against the same measure. -/
namespace Butson.TensorScale

open scoped ComplexConjugate

/-- Squared complex modulus occurring in the paired trace. -/
@[expose] noncomputable def mass (z : ℂ) : ℝ := ‖z‖ ^ 2

/-- Control near the trace maximum in terms of the loss in squared modulus. -/
structure PhaseBound (K : ℝ) (z : ℂ) : Prop where
  /-- The common error constant is nonnegative. -/
  nonneg : 0 ≤ K
  /-- The normalized trace lies in the closed unit disk. -/
  unit : ‖z‖ ≤ 1
  /-- Distance from one is bounded by the square root of the loss times `K`. -/
  start : ‖z - 1‖ ≤ K * Real.sqrt (1 - mass z)
  /-- The antisymmetric part is bounded by `K` times the loss to the three-halves power. -/
  phase : ‖z - conj z‖ ≤ K * (1 - mass z) * Real.sqrt (1 - mass z)

theorem mass_nonneg (z : ℂ) : 0 ≤ mass z := sq_nonneg _

theorem PhaseBound.le {K : ℝ} {z : ℂ} (h : PhaseBound K z) : mass z ≤ 1 :=
  pow_le_one₀ (norm_nonneg z) h.unit

private theorem geom {x : ℝ} (hx : 0 ≤ x) (m : ℕ) :
    (m : ℝ) * x^m * (1-x) + x^m ≤ 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    have e : 0 ≤ ((m : ℝ)+1) * x^m * (1-x)^2 :=
      mul_nonneg (mul_nonneg (by positivity) (pow_nonneg hx _)) (sq_nonneg _)
    rw [Nat.cast_succ, pow_succ]
    calc
      _ = (m : ℝ) * x^m * (1-x) + x^m - (((m : ℝ)+1) * x^m * (1-x)^2) := by ring
      _ ≤ _ := (sub_le_self _ e).trans ih

private theorem loss {x : ℝ} (hx : 0 ≤ x) (m : ℕ) :
    (m : ℝ) * x^m * (1-x) ≤ 1 :=
  (le_add_of_nonneg_right (pow_nonneg hx m)).trans (geom hx m)

private theorem root_loss {x : ℝ} (hx : 0 ≤ x) (h1 : x ≤ 1) {m : ℕ} (hm : 0 < m) :
    x^m * Real.sqrt (1-x) ≤ Real.sqrt (1/(m : ℝ)) := by
  have p : 0 < (m : ℝ) := by exact_mod_cast hm
  have h := sub_nonneg.mpr h1
  apply (sq_le_sq₀ (mul_nonneg (pow_nonneg hx m) (Real.sqrt_nonneg _))
    (Real.sqrt_nonneg _)).mp
  rw [mul_pow,Real.sq_sqrt h,Real.sq_sqrt (by positivity)]
  apply (le_div_iff₀ p).mpr
  have le : (x^m)^2 ≤ x^m := by
    rw [sq]
    exact mul_le_of_le_one_right (pow_nonneg hx m) (pow_le_one₀ hx h1)
  calc
    _ ≤ x^m * (1-x) * (m : ℝ) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right le h) p.le
    _ = (m : ℝ) * x^m * (1-x) := by ring
    _ ≤ 1 := loss hx m

private theorem powers {z v : ℂ} (hz : ‖z‖ ≤ 1) (hv : ‖v‖ ≤ 1) (m : ℕ) :
    ‖z^m - v^m‖ ≤ (m : ℝ) * ‖z-v‖ := by
  induction m with
  | zero => simp
  | succ m ih =>
    calc
      _ = ‖z^m * (z-v) + (z^m - v^m)*v‖ := by rw [pow_succ,pow_succ]; congr 1; ring
      _ ≤ ‖z^m * (z-v)‖ + ‖(z^m - v^m)*v‖ := norm_add_le _ _
      _ ≤ ‖z-v‖ + (m : ℝ) * ‖z-v‖ := by
        rw [norm_mul,norm_mul,norm_pow]
        exact add_le_add (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hz))
          ((mul_le_of_le_one_right (norm_nonneg _) hv).trans ih)
      _ = _ := by rw [Nat.cast_succ]; ring

private theorem even {K : ℝ} {z : ℂ} (h : PhaseBound K z) {m : ℕ} (hm : 0 < m) :
    ‖z^(12*m) - ((mass z ^ (6*m) : ℝ) : ℂ)‖ ≤
      6*K * Real.sqrt (1/(m : ℝ)) * mass z^m := by
  have p := mass_nonneg z
  have a := h.nonneg
  have b : ‖conj z‖ ≤ 1 := by rw [Complex.norm_conj]; exact h.unit
  have id : (mass z : ℂ) = z * conj z := by
    simpa only [mass, Complex.normSq_eq_norm_sq] using (Complex.mul_conj z).symm
  have pw : ‖z‖^(6*m) = mass z^m * mass z^m * mass z^m := by
    rw [show 6*m = 2*(m+m+m) by omega, pow_mul, pow_add, pow_add]; rfl
  rw [Complex.ofReal_pow,id,mul_pow,show 12*m = 6*m + 6*m by omega,
    pow_add,← mul_sub,norm_mul,norm_pow,pw]
  calc
    _ ≤ (mass z^m * mass z^m * mass z^m) *
        (((6*m : ℕ) : ℝ) * (K * (1-mass z) * Real.sqrt (1-mass z))) :=
      mul_le_mul_of_nonneg_left ((powers h.unit b (6*m)).trans
        (mul_le_mul_of_nonneg_left h.phase (Nat.cast_nonneg _))) (by positivity)
    _ = ((m : ℝ) * mass z^m * (1-mass z)) *
        ((mass z^m * Real.sqrt (1-mass z)) * (6*K * mass z^m)) := by
      rw [Nat.cast_mul]; norm_num; ring
    _ ≤ 1 * (Real.sqrt (1/(m : ℝ)) * (6*K * mass z^m)) :=
      mul_le_mul (loss p m)
        (mul_le_mul_of_nonneg_right (root_loss p h.le hm) (by positivity))
        (by positivity) zero_le_one
    _ = _ := by ring

private theorem tail {K : ℝ} {z : ℂ} (h : PhaseBound K z) {m k : ℕ}
    (hm : 0 < m) (hk : k < 12) :
    ‖z^(12*m+k) - z^(12*m)‖ ≤ 11*K * Real.sqrt (1/(m : ℝ)) * mass z^m := by
  have p := mass_nonneg z
  have a := h.nonneg
  have pw : ‖z‖^(12*m) ≤ mass z^m * mass z^m := by
    rw [← pow_add,show 12*m = 2*(6*m) by omega, pow_mul]
    exact pow_le_pow_of_le_one p h.le (by omega)
  have k11 : (k : ℝ) ≤ 11 := by exact_mod_cast (show k ≤ 11 by omega)
  have diff := powers h.unit (show ‖(1 : ℂ)‖ ≤ 1 by simp) k
  rw [one_pow] at diff
  calc
    _ = ‖z^(12*m) * (z^k - 1)‖ := by rw [pow_add,mul_sub,mul_one]
    _ ≤ (mass z^m * mass z^m) * (11 * (K * Real.sqrt (1-mass z))) := by
      rw [norm_mul,norm_pow]
      exact mul_le_mul pw (diff.trans (mul_le_mul k11 h.start (norm_nonneg _) (by norm_num)))
        (norm_nonneg _) (by positivity)
    _ = (mass z^m * Real.sqrt (1-mass z)) * (11*K * mass z^m) := by ring
    _ ≤ Real.sqrt (1/(m : ℝ)) * (11*K * mass z^m) :=
      mul_le_mul_of_nonneg_right (root_loss p h.le hm) (by positivity)
    _ = _ := by ring

/-- Error factor decaying as the inverse square root of the moment order. -/
@[expose] noncomputable def err (K : ℝ) (m : ℕ) : ℝ :=
  17*K * Real.sqrt (1/(m : ℝ))

theorem sample {K : ℝ} {z : ℂ} (h : PhaseBound K z) {m k : ℕ}
    (hm : 0 < m) (hk : k < 12) :
    |(z^(12*m+k)).re - mass z^(6*m)| ≤ err K m * mass z^m := by
  let c : ℂ := ((mass z^(6*m) : ℝ) : ℂ)
  have re := Complex.abs_re_le_norm (z^(12*m+k) - ((mass z^(6*m) : ℝ) : ℂ))
  rw [Complex.sub_re,Complex.ofReal_re] at re
  apply re.trans
  calc
    _ = ‖(z^(12*m+k) - z^(12*m)) + (z^(12*m) - c)‖ := by
      rw [sub_add_sub_cancel]
    _ ≤ _ := norm_add_le _ _
    _ ≤ 11*K * Real.sqrt (1/(m : ℝ)) * mass z^m +
        6*K * Real.sqrt (1/(m : ℝ)) * mass z^m :=
      add_le_add (tail h hm hk) (even h hm)
    _ = _ := by unfold err; ring

end Butson.TensorScale
