module

public import ConductorDescent.Applications.ScalarStep

/-!
# Equal scores have equal states

The strict order of the stamps makes the scores
nondecreasing. Two entries of equal score are therefore
connected by consecutive entries of that same score.
-/

public section

namespace ConductorDescent.Pentagon.Scalar

variable {p n i j : ℕ} {xs ws : List ℕ} {f : ℕ → ℕ}

theorem increase (h : steps p n xs (stamp f ws) = true) (hij : i < j) (hj : j < n) :
    stamp f ws i < stamp f ws j := by
  induction j with
  | zero => omega
  | succ j ih =>
    have hh := from_steps h hj
    simp only [advance, Bool.and_eq_true, decide_eq_true_eq] at hh
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hij) with he | rfl
    · exact (ih he (by omega)).trans hh.1.1
    exact hh.1.1

theorem monotone (h : steps p n xs (stamp f ws) = true) (hij : i ≤ j) (hj : j < n) :
    stamp f ws i ≤ stamp f ws j := by
  rcases Nat.lt_or_eq_of_le hij with he | rfl
  · exact (increase h he hj).le
  exact le_rfl

private theorem scores (h : steps p n xs (stamp f ws) = true) (hij : i ≤ j) (hj : j < n) :
    f (record ws i) ≤ f (record ws j) := by
  have hh := Nat.div_le_div_right (monotone h hij hj) (c := base)
  rwa [stamp_score, stamp_score] at hh

private theorem forward (h : steps p n xs (stamp f ws) = true) (hij : i ≤ j) (hj : j < n)
    (he : f (record ws i) = f (record ws j)) :
    state p (entry ws i) = state p (entry ws j) := by
  induction j with
  | zero => rw [Nat.eq_zero_of_le_zero hij]
  | succ j ih =>
    rcases Nat.lt_or_eq_of_le hij with hn | rfl
    · have hm : f (record ws i) = f (record ws j) := by
        apply Nat.le_antisymm (scores h (by omega) (by omega))
        exact (scores h (Nat.le_succ _) hj).trans he.ge
      have hv := from_steps h hj
      simp only [advance, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
        beq_iff_eq, stamp_score, stamp_entry] at hv
      exact (ih (by omega) (by omega) hm).trans
        (hv.2.resolve_left (hm.symm.trans he).not_lt)
    rfl

theorem uniform (h : steps p n xs (stamp f ws) = true) (hi : i < n) (hj : j < n)
    (he : f (record ws i) = f (record ws j)) :
    state p (entry ws i) = state p (entry ws j) := by
  rcases Nat.le_total i j with hh | hh
  · exact forward h hh hj he
  exact (forward h hh hi he.symm).symm

end ConductorDescent.Pentagon.Scalar
