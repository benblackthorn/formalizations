module

public import BHKarlssonSeed
public import BHKarlssonBranches

public section

noncomputable section

namespace BHKarlsson

open scoped ComplexConjugate

/-- Solve one projective matching equation with a prescribed square-root branch. -/
@[expose] def choosePhase (a b x y₀ : ℂ) := branch y₀ (move a b (x^2))

/-- Determine the vertical phases from x, then the other horizontal phase
    by inverting the upper right matching equation. -/
@[expose] def fill (a b x : ℂ) (y₀ : ℂ) : Parameters :=
  let y := choosePhase a b x y₀
  let v := choosePhase (-1-a) (-1-b) x (conj y₀)
  let u := choosePhase (-1-a) (conj (-1-b)) y Complex.I
  ⟨a,b,x,u,y,v⟩

private theorem choose_spec {a b x y₀ : ℂ} (hy : y₀ ≠ 0) (hx : Phase x)
    (ne : den a b (x^2) ≠ 0) :
    Phase (choosePhase a b x y₀) ∧ (choosePhase a b x y₀)^2 = move a b (x^2) := by
  have hm := move_phase hx.square ne
  have e : (choosePhase a b x y₀)^2 = move a b (x^2) := branch_sq hy hm.ne
  exact ⟨Phase.of_square (e.symm ▸ hm), e⟩

theorem filled_valid {a b x y₀ : ℂ} (hy : y₀ ≠ 0) (ha : Balanced a b)
    (hb : Balanced (-1-a) (-1-b)) (tr : TraceMatch a b (-1-a) (-1-b)) (hx : Phase x)
    (da : den a b (x^2) ≠ 0) (db : den (-1-a) (-1-b) (x^2) ≠ 0)
    (di : den (-1-a) (conj (-1-b)) ((choosePhase a b x y₀)^2) ≠ 0) :
    Valid (fill a b x y₀) := by
  have yy := choose_spec hy hx da
  have vv := choose_spec ((map_ne_zero_iff _ (starRingEnd ℂ).injective).mpr hy) hx db
  have uu := choose_spec Complex.I_ne_zero yy.1 di
  have xy := match_move da yy.2
  have xv := match_move db vv.2
  have uy := match_inverse di uu.2
  exact ⟨ha, hb, hx, uu.1, yy.1, vv.1, xy, uy, xv, close_match tr db xy uy xv⟩

theorem choose_first {r : ℝ} (h : r^2 = 2) :
    choosePhase (entry r 1) (entry (-r) 1) 1 (anchor r) = anchor r := by
  rw [choosePhase, one_pow, move_first h, ← anchor_sq h, branch_origin (anchor_phase h).ne]

theorem fill_initial {r : ℝ} (h : r^2 = 2) :
    fill (entry r 1) (entry (-r) 1) 1 (anchor r) = initial r := by
  have e : conj (anchor r) ^ 2 = -Complex.I := by
    rw [← map_pow, anchor_sq h, Complex.conj_I]
  have second : choosePhase (-1-entry r 1) (-1-entry (-r) 1) 1 (conj (anchor r)) =
      conj (anchor r) := by
    rw [choosePhase, one_pow, move_second h, ← e, branch_origin (anchor_other h).ne]
  have third : choosePhase (-1-entry r 1) (conj (-1-entry (-r) 1)) (anchor r) Complex.I =
      Complex.I := by
    rw [choosePhase, anchor_sq h, move_third h, ← Complex.I_sq, branch_origin Complex.I_ne_zero]
  simp only [fill, choose_first h, second, third, initial]

variable {a b x : Point → ℂ}

theorem analytic_den (ha : AnalyticAt ℝ a 0) (hb : AnalyticAt ℝ b 0)
    (hx : AnalyticAt ℝ x 0) : AnalyticAt ℝ (fun t => den (a t) (b t) (x t ^ 2)) 0 :=
  ((analytic_conj hb).pow 2).sub (((analytic_conj ha).pow 2).mul (hx.pow 2))

theorem analytic_choice {y₀ : ℂ} (ha : AnalyticAt ℝ a 0) (hb : AnalyticAt ℝ b 0)
    (hx : AnalyticAt ℝ x 0) (hy : y₀ ≠ 0) (ne : den (a 0) (b 0) (x 0 ^ 2) ≠ 0)
    (e : move (a 0) (b 0) (x 0 ^ 2) = y₀ ^ 2) :
    AnalyticAt ℝ (fun t => choosePhase (a t) (b t) (x t) y₀) 0 := by
  have m : AnalyticAt ℝ (fun t => move (a t) (b t) (x t ^ 2)) 0 :=
    ((ha.pow 2).sub ((hb.pow 2).mul (hx.pow 2))).div (analytic_den ha hb hx) ne
  exact analytic_branch m hy e

end BHKarlsson
end
