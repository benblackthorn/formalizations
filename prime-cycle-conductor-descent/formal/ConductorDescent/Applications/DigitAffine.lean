module

public import ConductorDescent.Applications.DigitSplit

/-!
# Affine equations for a fixed tail

Replicate each coefficient over the q proposed tails. In a
single position this is substitution of the proposed values
in every term involving at least one tail coordinate.
-/

public section

namespace ConductorDescent.DigitCheck

/-- Coefficient of an unknown after substituting the last e coordinates. -/
@[expose]
def linearTail (w q k e : ℕ) (A : ℕ → Lanes) (f : Lanes) (j : ℕ) : Lanes :=
  total (fun i => times (broadcast w q (get w (triangle (k + i) + j) f)) (A i)) e

/-- Constant term obtained by substituting the last e coordinates. -/
@[expose]
def constantTail (w q k e : ℕ) (A : ℕ → Lanes) (f : Lanes) : Lanes :=
  total (fun i => total (fun j =>
    times (broadcast w q (get w (triangle (k + i) + (k + j)) f))
      (times (A i) (A j))) (i + 1)) e

/-- Affine part of one quadratic, in homogeneous coordinates. -/
@[expose]
def affine (w q k e : ℕ) (A : ℕ → Lanes) (f : Lanes) : Lanes :=
  collect (w * q) (fun j => if j = k then constantTail w q k e A f
    else linearTail w q k e A f j) (k + 1)

/-- Affine parts of consecutive rows starting after the initial triangular block. -/
@[expose]
def affineMatrix (w q k e : ℕ) (A : ℕ → Lanes) (P : ℕ → Lanes) (i : ℕ) : Lanes :=
  affine w q k e A (P (triangle k + i))

/-- At the specified position the packed parameters give the desired tail. -/
@[expose]
def TailAt (w p o k e : ℕ) (A : ℕ → Lanes) (y : Word) : Prop :=
  ∀ i < e, coeff w p o (A i) = y (k + i)

variable {w p q o k e : ℕ} {A : ℕ → Lanes} {y : Word}

theorem sample (hp : p < w) (ho : o < q) (j : ℕ) (f : Lanes) :
    (broadcast w q (get w j f)).atBit (o * w + p) = coeff w p j f :=
  (coeff_broadcast hp ho _).trans (at_get _ _ _ _)

theorem TailAt.linear (h : TailAt w p o k e A y) (hp : p < w) (ho : o < q) (f : Lanes)
    (j : ℕ) : (linearTail w q k e A f j).atBit (o * w + p) =
      ∑ i ∈ Finset.range e, coeff w p (triangle (k + i) + j) f * y (k + i) := by
  rw [linearTail, at_total]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [at_times, sample hp ho, ← coeff, h i (Finset.mem_range.mp hi)]

theorem TailAt.constant (h : TailAt w p o k e A y) (hp : p < w) (ho : o < q) (f : Lanes) :
    (constantTail w q k e A f).atBit (o * w + p) = highTerms w p k e f y := by
  rw [constantTail, at_total, highTerms]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [at_total]
  refine Finset.sum_congr rfl fun j hj => ?_
  have h₁ := Finset.mem_range.mp hi
  have h₂ := Finset.mem_range.mp hj
  rw [at_times, sample hp ho, at_times, ← coeff, ← coeff, h i h₁, h j (by omega)]

theorem TailAt.score (h : TailAt w p o k e A y) (hp : p < w) (ho : o < q) (f : Lanes) :
    DigitCheck.score (w * q) (o * w + p) (k + 1) (affine w q k e A f) (augment k y) =
      crossTerms w p k e f y + highTerms w p k e f y := by
  rw [DigitCheck.score, Finset.sum_range_succ, crossTerms]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun j hj => ?_) ?_
  · have he := Finset.mem_range.mp hj
    rw [affine, coeff_collect (field_bound hp ho) (Nat.lt_succ_of_lt he)]
    rw [ite_eq_right he.ne, h.linear hp ho, augment, ite_eq_right he.ne]
  rw [affine, coeff_collect (field_bound hp ho) (Nat.lt_succ_self _)]
  rw [ite_eq_left rfl, h.constant hp ho, augment, ite_eq_left rfl, mul_one]

end ConductorDescent.DigitCheck
