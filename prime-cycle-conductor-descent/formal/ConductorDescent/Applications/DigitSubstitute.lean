module

public import ConductorDescent.Applications.DigitPivot

/-!
# Solving one pivot equation

Only coordinates to the right of the pivot contribute to
its value. The rows already computed for those coordinates
may be substituted together.
-/

public section

namespace ConductorDescent.DigitCheck

/-- Read an entire row of substitutes, with the opposite sign. -/
@[expose]
def substitute (w n d : ℕ) (u : Lanes) (B : ℕ → Lanes) : Lanes :=
  minus (total (fun i => times (broadcast w d (get w i u)) (B i)) n)

variable {w p n m d j : ℕ} {M B : ℕ → Lanes} {x y : Word}

theorem score_substitute (hp : p < w) (u : Lanes) :
    score w p d (substitute w n d u B) y =
      -score w p n u (fun i => score w p d (B i) y) := by
  rw [substitute, score_minus, score_total]
  conv_rhs => arg 1; rw [score]
  simp only [score_times hp, at_get]

private theorem trailing (hp : p < w) (hj : j < n)
    (hz : coeff w p j (pivot w n m M j) ≠ 0) :
    score w p n (pivot w n m M j) x =
      score w p n (pivot w n m M j) (fun i => if i ≤ j then 0 else x i) + x j := by
  have hx : x j = ∑ i ∈ Finset.range n, if i = j then x i else 0 := by
    rw [Finset.sum_ite_eq', ite_eq_left (Finset.mem_range.mpr hj)]
  rw [score, score]
  conv_rhs => rhs; rw [hx]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rcases lt_trichotomy i j with hl | rfl | hl
  · simp [pivot_lower hp hj hl, hl.ne]
  · simp [pivot_monic hp hj hz]
  simp [hl.not_ge, hl.ne']

theorem Satisfies.substitute (h : Satisfies w p n m M x) (hp : p < w) (hj : j < n)
    (hz : coeff w p j (pivot w n m M j) ≠ 0)
    (hb : ∀ i < n, score w p d (B i) y = if i ≤ j then 0 else x i) :
    score w p d (DigitCheck.substitute w n d (pivot w n m M j) B) y = x j := by
  have he : score w p n (pivot w n m M j) x = 0 := (h.clear hp j).normal hp j
  rw [trailing hp hj hz] at he
  rw [score_substitute hp]
  have hh : score w p n (pivot w n m M j) (fun i => score w p d (B i) y) =
      score w p n (pivot w n m M j) (fun i => if i ≤ j then 0 else x i) :=
    Finset.sum_congr rfl fun i hi => congrArg (_ * ·) (hb i (Finset.mem_range.mp hi))
  rw [hh]
  exact (eq_neg_of_add_eq_zero_right he).symm

end ConductorDescent.DigitCheck
