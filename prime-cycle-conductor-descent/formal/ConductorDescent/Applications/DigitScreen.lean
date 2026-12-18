module

public import ConductorDescent.Applications.DigitCandidate

/-!
# Testing a candidate on the original forms

Each nonzero evaluation removes the corresponding positions.
Stop as soon as no position remains. A genuine solution
survives every step.
-/

public section

namespace ConductorDescent.DigitCheck

/-- Drop positions given by a set of bits. -/
@[expose]
def dropBits (a b : ℕ) : ℕ := choose a 0 b

/-- Evaluate one triangular array at packed coordinate values. -/
@[expose]
def evaluate (w q d : ℕ) (x : ℕ → Lanes) (f : Lanes) : Lanes :=
  total (fun i => total (fun j =>
    times (broadcast w q (get w (triangle i + j) f)) (times (x i) (x j))) (i + 1)) d

/-- Test whether the indicated rows eliminate all the remaining positions. -/
@[expose]
def screen (w q d : ℕ) (x Q : ℕ → Lanes) : ℕ → ℕ → Bool
  | 0, b => b == 0
  | r + 1, b => if b = 0 then true else
    screen w q d x Q r (dropBits (evaluate w q d x (Q r)).nz b)

variable {w p q o d r a b : ℕ} {x Q : ℕ → Lanes} {y z : Word}

theorem kept (ha : ¬a.testBit p = true) (hb : b.testBit p = true) :
    (dropBits a b).testBit p = true := by
  rw [dropBits, choose_bit, ite_eq_right ha, hb]

theorem marked (hb : b.testBit p = true) : b ≠ 0 := by
  rintro rfl
  simp at hb

theorem at_evaluate (hp : p < w) (ho : o < q) (hx : ∀ i < d, (x i).atBit (o * w + p) = y i)
    (hz : Products d z y) (f : Lanes) :
    (evaluate w q d x f).atBit (o * w + p) = score w p (triangle d) f z := by
  rw [evaluate, at_total, hz.triangular le_rfl, triangular]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [at_total]
  refine Finset.sum_congr rfl fun j hj => ?_
  have h₁ := Finset.mem_range.mp hi
  have h₂ := Finset.mem_range.mp hj
  rw [at_times, sample hp ho, at_times, hx i h₁, hx j (by omega)]

theorem survives (hp : p < w) (ho : o < q) (hx : ∀ i < d, (x i).atBit (o * w + p) = y i)
    (hz : Products d z y) (hs : Satisfies w p (triangle d) r Q z)
    (hb : b.testBit (o * w + p) = true) : screen w q d x Q r b = false := by
  induction r generalizing b with
  | zero => simp [screen, marked hb]
  | succ r ih =>
    rw [screen, ite_eq_right (marked hb)]
    refine ih (fun i hi => hs i (by omega)) (kept ?_ hb)
    rw [at_nonzero, at_evaluate hp ho hx hz, hs r (Nat.lt_succ_self r)]
    exact not_not.mpr rfl

end ConductorDescent.DigitCheck
