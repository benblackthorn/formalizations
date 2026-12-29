module

public import BHPrintedPairStatements

public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Topology.Order.OrderClosed


public section

/- Signed limits first. The strict eventual gauge bounds justify both
   natural subtractions; they are not assumptions about dephasing. -/
noncomputable section
namespace Butson.DirectionLaw.Exceptional.PowerTrace
open Filter
open scoped Topology

export BHPrintedPair.P12 (N)
/-- Number of independent row and column phases at the given tensor order. -/
@[expose] def gauge (r : ℕ) : ℕ := 2 * N r - 1
/-- Subtract the row and column phase dimensions from a full dimension sequence. -/
@[expose] def cut (D : ℕ → ℕ) (r : ℕ) : ℕ := D r - gauge r

theorem order_square (r : ℕ) : (N r : ℝ)^2 = (625 : ℝ)^r := by
  calc
    _ = ((25 : ℝ)^r)^2 := by norm_num [N]
    _ = ((25 : ℝ)^2)^r := by rw [← pow_mul, ← pow_mul, Nat.mul_comm]
    _ = _ := by norm_num

theorem gauge_cast (r : ℕ) : (gauge r : ℝ) = 2 * (25 : ℝ)^r - 1 := by
  have p : 0 < 2 * N r := by unfold N; positivity
  unfold gauge
  rw [Nat.cast_sub (show 1 ≤ 2 * N r from p)]
  norm_num [N]

theorem gauge_limit :
    Tendsto (fun r : ℕ => (gauge r : ℝ) / (625 : ℝ)^r) atTop (𝓝 0) := by
  have a : Tendsto (fun r : ℕ => ((25 : ℝ)/625)^r) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have b : Tendsto (fun r : ℕ => ((1 : ℝ)/625)^r) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have h := (a.const_mul (2 : ℝ)).sub b
  rw [mul_zero, sub_zero] at h
  refine Tendsto.congr' ?_ h
  apply Eventually.of_forall
  intro r
  change 2 * ((25 : ℝ)/625)^r - ((1 : ℝ)/625)^r = (gauge r : ℝ) / (625 : ℝ)^r
  rw [gauge_cast, div_pow, div_pow, one_pow, sub_div, mul_div_assoc]

variable {E J D : ℕ → ℕ} {a : ℝ}

theorem cut_limit (ha : 0 < a)
    (h : Tendsto (fun r : ℕ => (D r : ℝ) / (625 : ℝ)^r) atTop (𝓝 a)) :
    Tendsto (fun r : ℕ => (cut D r : ℝ) / (625 : ℝ)^r) atTop (𝓝 a) ∧
    ∀ᶠ r in atTop, gauge r < D r := by
  have l := h.sub gauge_limit
  rw [sub_zero] at l
  have large : ∀ᶠ r in atTop, gauge r < D r := by
    filter_upwards [l.eventually_const_lt ha] with r hr
    rw [← sub_div] at hr
    have hp : (0 : ℝ) < 625 ^ r := by positivity
    exact_mod_cast (sub_pos.mp ((div_pos_iff_of_pos_right hp).mp hr))
  refine ⟨Tendsto.congr' ?_ l, large⟩
  filter_upwards [large] with r hr
  change (D r : ℝ) / (625 : ℝ)^r - (gauge r : ℝ) / (625 : ℝ)^r =
    ((D r - gauge r : ℕ) : ℝ) / (625 : ℝ)^r
  rw [Nat.cast_sub hr.le, sub_div]

/-- Limiting normalized dimensions, eventual positivity and limiting rational share. -/
structure Rates (E J : ℕ → ℕ) : Prop where
  /-- The real dimension per matrix entry tends to one tenth. -/
  real_limit : Tendsto (fun r : ℕ => (E r : ℝ) / (N r : ℝ)^2) atTop (𝓝 (1 / 10))
  /-- The rational dimension per matrix entry tends to the reciprocal joint order. -/
  rational_limit : Tendsto (fun r : ℕ => (J r : ℝ) / (N r : ℝ)^2) atTop (𝓝 (1 / 6635520))
  /-- Both dimensions are eventually positive. -/
  positive : ∀ᶠ r in atTop, 0 < E r ∧ 0 < J r
  /-- The rational share tends to the ratio of the two group orders. -/
  ratio : Tendsto (fun r : ℕ => (J r : ℝ) / (E r : ℝ)) atTop (𝓝 (1 / 663552))

private theorem eventually_pos (ha : 0 < a)
    (h : Tendsto (fun r : ℕ => (D r : ℝ) / (625 : ℝ)^r) atTop (𝓝 a)) :
    ∀ᶠ r in atTop, 0 < D r := by
  filter_upwards [h.eventually_const_lt ha] with r hr
  have hp : (0 : ℝ) < 625 ^ r := by positivity
  exact_mod_cast ((div_pos_iff_of_pos_right hp).mp hr)

theorem rates
    (he : Tendsto (fun r : ℕ => (E r : ℝ) / (625 : ℝ)^r) atTop (𝓝 (1 / 10)))
    (hj : Tendsto (fun r : ℕ => (J r : ℝ) / (625 : ℝ)^r) atTop (𝓝 (1 / 6635520))) :
    Rates E J := by
  refine ⟨?_, ?_, (eventually_pos (by norm_num : (0 : ℝ) < 1/10) he).and
    (eventually_pos (by norm_num : (0 : ℝ) < 1/6635520) hj), ?_⟩
  · simpa only [order_square] using he
  · simpa only [order_square] using hj
  · have h := hj.div he (by norm_num)
    rw [show ((1 : ℝ)/6635520) / (1/10) = 1/663552 by norm_num] at h
    refine Tendsto.congr' ?_ h
    apply Eventually.of_forall
    intro r
    change ((J r : ℝ) / (625 : ℝ)^r) / ((E r : ℝ) / (625 : ℝ)^r) = (J r : ℝ) / (E r : ℝ)
    have hp : (0 : ℝ) < 625 ^ r := by positivity
    rw [div_div_div_cancel_right₀ hp.ne']

end Butson.DirectionLaw.Exceptional.PowerTrace
