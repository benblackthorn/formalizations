module

public import ConductorDescent.Applications.QuarterComparison
public import ConductorDescent.Census24.PositiveFrame

/-!
# Exchanging the two children

Exchanging either pair of opposite columns preserves the
real comparison and reverses the imaginary one. Thus a
single bit suffices to record relative orientation.
-/

public section

namespace ConductorDescent.Pentagon.Quarter

open Pentagon.Positive

private theorem even_change (u v : Bool) (F : Frame 5 4) :
    evenPart (change u v F) = if u then -evenPart F else evenPart F := by
  cases u
  · rfl
  funext d
  rw [ite_eq_left rfl, Pi.neg_apply]
  change (F 2 d : ℤ) - F 0 d = -((F 0 d : ℤ) - F 2 d)
  omega

private theorem odd_change (u v : Bool) (F : Frame 5 4) :
    oddPart (change u v F) = if v then -oddPart F else oddPart F := by
  cases v
  · rfl
  funext d
  rw [ite_eq_left rfl, Pi.neg_apply]
  change (F 3 d : ℤ) - F 1 d = -((F 1 d : ℤ) - F 3 d)
  omega

theorem real_change (u v : Bool) (F : Frame 5 4) :
    realScore (change u v F) = realScore F := by
  rw [realScore, even_change, odd_change]
  cases u <;> cases v <;>
    simp only [realScore, Bool.false_eq_true, ite_true, ite_false, neg_left, neg_right, neg_neg]

theorem skew_change (u v : Bool) (F : Frame 5 4) :
    skewScore (change u v F) = if u = v then skewScore F else -skewScore F := by
  rw [skewScore, even_change, odd_change]
  cases u <;> cases v <;>
    simp only [skewScore, Bool.false_eq_true, Bool.true_eq_false, ite_true, ite_false, neg_left,
      neg_right, neg_neg, mul_neg]

end ConductorDescent.Pentagon.Quarter
