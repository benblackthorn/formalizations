module

public import BHKarlssonParameters

public section

noncomputable section

namespace BHKarlsson

open Filter
open scoped Topology ComplexConjugate

private theorem no_poles (c : Bool) :
    let p := params c 0
    den p.a p.b (p.x^2) ≠ 0 ∧
    den (-1-p.a) (-1-p.b) (p.x^2) ≠ 0 ∧
    den (-1-p.a) (conj (-1-p.b)) (p.y^2) ≠ 0 := by
  simpa only [params_zero, initial, one_pow, anchor_sq (pole_sq c)] using regular (pole_sq c)

private theorem other_a (c : Bool) :
    AnalyticAt ℝ (fun t => -1 - (params c t).a) 0 :=
  analyticAt_const.sub (first_analytic c)

private theorem other_b (c : Bool) :
    AnalyticAt ℝ (fun t => -1 - (params c t).b) 0 :=
  analyticAt_const.sub (second_analytic c)

theorem x_analytic (c : Bool) : AnalyticAt ℝ (fun t => (params c t).x) 0 := analytic_spin

theorem y_analytic (c : Bool) : AnalyticAt ℝ (fun t => (params c t).y) 0 := by
  apply analytic_choice (first_analytic c) (second_analytic c) (x_analytic c)
    (anchor_phase (pole_sq c)).ne (no_poles c).1
  simp only [params_zero, initial, one_pow, anchor_sq (pole_sq c), move_first (pole_sq c)]

theorem v_analytic (c : Bool) : AnalyticAt ℝ (fun t => (params c t).v) 0 := by
  apply analytic_choice (other_a c) (other_b c) (x_analytic c) (anchor_other (pole_sq c)).ne
    (no_poles c).2.1
  simp only [params_zero, initial, one_pow, ← map_pow, anchor_sq (pole_sq c),
    Complex.conj_I, move_second (pole_sq c)]

theorem u_analytic (c : Bool) : AnalyticAt ℝ (fun t => (params c t).u) 0 := by
  apply analytic_choice (other_a c) (analytic_conj (other_b c)) (y_analytic c) Complex.I_ne_zero
    (no_poles c).2.2
  simp only [params_zero, initial, anchor_sq (pole_sq c), Complex.I_sq, move_third (pole_sq c)]

theorem params_valid (c : Bool) : ∀ᶠ t in 𝓝 (0 : Point), Valid (params c t) := by
  have da := analytic_den (first_analytic c) (second_analytic c) (x_analytic c)
  have db := analytic_den (other_a c) (other_b c) (x_analytic c)
  have di := analytic_den (other_a c) (analytic_conj (other_b c)) (y_analytic c)
  filter_upwards [radius_law c, da.continuousAt.eventually_ne (no_poles c).1,
    db.continuousAt.eventually_ne (no_poles c).2.1,
    di.continuousAt.eventually_ne (no_poles c).2.2] with t ht ha hb hi
  exact filled_valid (anchor_phase (pole_sq c)).ne (balanced ht) (balanced_other ht)
    (trace_match ht) (spin_phase (t 0)) ha hb hi

end BHKarlsson
end
