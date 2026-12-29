module

public import BHP6PackedMissingPoint

public section

namespace BHP6.SignedBase

/-- The real original-coordinate matrix has rank at least 21 on the
whole unit circle, not just the rationally parametrized open chart.
This lemma makes no upper-rank or historical sample-trace claim. -/
theorem physical_circle_rank (u v : ℝ) (hc : u*u + v*v = 1) :
    21 ≤ (physical u v).rank := by
  by_cases miss : u = -1
  · subst u
    have hv : v = 0 := mul_self_eq_zero.mp (by nlinarith only [hc])
    subst v
    exact lower_of_mark _ .second (by rw [missed_second]; norm_num)
  have hn : 1+u ≠ 0 := by intro h; apply miss; linarith
  let t := v/(1+u)
  have hv2 : v^2 = (1-u)*(1+u) := by nlinarith only [hc]
  have ht : t^2 = (1-u)/(1+u) := by
    unfold t
    rw [div_pow, hv2]
    field_simp [hn]
  have hh : (1+u)*(1+t^2) = 2 := by
    rw [ht]
    field_simp [hn]; ring
  have idt : (1+u)*t = v := by unfold t; field_simp [hn]
  have den : 1+t^2 ≠ 0 := by nlinarith [sq_nonneg t]
  have hU : (1-t^2)/(1+t^2) = u := by
    apply (div_eq_iff den).2
    nlinarith only [hh]
  have hV : (2*t)/(1+t^2) = v := by
    apply (div_eq_iff den).2
    calc
      _ = ((1+u)*(1+t^2))*t := by rw [hh]
      _ = (1+u)*t*(1+t^2) := by ring
      _ = _ := by rw [idt]
  have final := physicalAt_rank t
  unfold physicalAt at final
  rwa [hU,hV] at final

end BHP6.SignedBase
