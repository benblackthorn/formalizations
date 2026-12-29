module

public import BHKarlssonMatch


public section

noncomputable section

namespace BHKarlsson

open scoped ComplexConjugate

/-- A central entry written in real coordinates on the ellipsoid. -/
@[expose] def entry (r u : ℝ) : ℂ := ⟨(r-1)/2,u/2⟩

theorem complement (r u : ℝ) : -1 - entry r u = entry (-r) (-u) := by
  apply Complex.ext <;> simp [entry] <;> ring

theorem balanced {r u v : ℝ} (q : 2*r^2 + u^2 + v^2 = 6) :
    Balanced (entry r u) (entry (-r) v) := by
  unfold Balanced
  apply Complex.ext <;> simp [entry, Complex.mul_re, Complex.mul_im]
  · linear_combination q / 4
  · ring

theorem balanced_other {r u v : ℝ} (q : 2*r^2 + u^2 + v^2 = 6) :
    Balanced (-1-entry r u) (-1-entry (-r) v) := by
  rw [complement, complement]
  apply balanced
  simpa using q

private theorem trace_entry (r u : ℝ) :
    let a := entry r u
    let c := -1 - a
    a^2 * conj c^2 + c^2 * conj a^2 =
      (((r^2 + u^2 - 1)^2 / 8 - u^2 / 2 : ℝ) : ℂ) := by
  dsimp only
  rw [complement]
  apply Complex.ext <;> simp [entry, pow_two, Complex.mul_re, Complex.mul_im] <;> ring

theorem trace_match {r u v : ℝ} (q : 2*r^2 + u^2 + v^2 = 6) :
    TraceMatch (entry r u) (entry (-r) v) (-1-entry r u) (-1-entry (-r) v) := by
  unfold TraceMatch
  rw [trace_entry, trace_entry, Complex.ofReal_inj]
  linear_combination (u^2-v^2) * q / 8

end BHKarlsson
end
