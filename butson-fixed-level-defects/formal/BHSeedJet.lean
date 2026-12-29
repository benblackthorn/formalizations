module

public import BHSeedScalar
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Calculus.Deriv.Add

public section

noncomputable section

namespace BHRamification.Eighth

open scoped ComplexConjugate

/-- Value and real-direction derivative in the eighth-root basis. -/
@[expose] def At (f : ℝ → ℂ) (x v : Dig) : Prop :=
  f 0 = val x ∧ HasDerivAt f (val v) 0

theorem val_zero : val 0 = 0 := by simp [val]

theorem val_int (n : ℤ) : val (n,0,0,0) = n := by simp [val]

namespace At

variable {f g : ℝ → ℂ} {a b c d : Dig}

theorem fixed {x : ℂ} (e : x = val a) : At (fun _ => x) a 0 :=
  ⟨e, by rw [val_zero]; exact hasDerivAt_const (0 : ℝ) x⟩

theorem add (u : At f a b) (v : At g c d) :
    At (fun t => f t + g t) (plus a c) (plus b d) := by
  unfold At
  rw [val_plus, val_plus]
  exact ⟨congrArg₂ (· + ·) u.1 v.1, u.2.add v.2⟩

theorem neg (u : At f a b) :
    At (fun t => -f t) (-a) (-b) := by
  unfold At
  rw [val_neg, val_neg]
  exact ⟨congrArg Neg.neg u.1, u.2.neg⟩

theorem sub (u : At f a b) (v : At g c d) :
    At (fun t => f t - g t) (plus a (-c)) (plus b (-d)) := by
  simpa only [sub_eq_add_neg] using u.add v.neg

theorem mul (u : At f a b) (v : At g c d) :
    At (fun t => f t * g t) (times a c) (plus (times b c) (times a d)) := by
  unfold At
  rw [val_times, val_plus, val_times, val_times, ← u.1, ← v.1]
  exact ⟨rfl, u.2.mul v.2⟩

theorem conjugate (u : At f a b) : At (fun t => conj (f t)) (bar a) (bar b) := by
  unfold At
  rw [val_bar, val_bar, ← u.1]
  exact ⟨rfl, u.2.star⟩

theorem sq (u : At f a b) :
    At (fun t => f t ^ 2) (times a a) (plus (times b a) (times a b)) := by
  simpa only [pow_two] using u.mul u

theorem reduce (u : At f a b) (v : a = c) (w : b = d) : At f c d :=
  v ▸ w ▸ u

end At
end BHRamification.Eighth
end
