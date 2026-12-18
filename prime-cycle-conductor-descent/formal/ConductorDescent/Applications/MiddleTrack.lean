module

public import ConductorDescent.Applications.DigitTimes
public import ConductorDescent.Applications.DigitBroadcast
public import ConductorDescent.Applications.MotionHat

/-!
# Products of time words in parallel

Give each time a field of w bits and store two copies of
the second word consecutively. For summand j, discarding
the first 29−j fields aligns all output coefficients.
-/

public section

namespace ConductorDescent.MiddleMasks

open Motion DigitCheck

/-- A word of parallel field elements in cyclic time order. -/
abbrev Track := ℕ → Lanes

/-- All coefficients of a product in the time algebra, before unpacking. -/
@[expose]
def product (w : ℕ) (a b : Track) : Lanes :=
  let v := collect w (fun i => b (i % 29)) 58
  total (fun j => times (broadcast w 29 (a j)) (get w (29 - j) v)) 29

/-- Product in the cyclic time algebra, in parallel. -/
@[expose]
def mul (w : ℕ) (a b : Track) (i : ℕ) : Lanes :=
  get w i (product w a b)

/-- Reversal about the identity. -/
@[expose]
def rev (a : Track) (i : ℕ) : Lanes := a ((29 - i) % 29)

/-- Sum in the time algebra. -/
@[expose]
def add (a b : Track) (i : ℕ) : Lanes := plus (a i) (b i)

/-- Difference in the time algebra. -/
@[expose]
def sub (a b : Track) (i : ℕ) : Lanes := diff (a i) (b i)


/-- The selected bit of every entry gives the stated time word. -/
@[expose]
def Reads (p : ℕ) (a : Track) (u : ResidueWord) : Prop :=
  ∀ i < 29, (a i).atBit p = u (time i)

variable {w p : ℕ} {a b : Track} {u v : ResidueWord}

theorem Reads.add (ha : Reads p a u) (hb : Reads p b v) :
    Reads p (MiddleMasks.add a b) (u + v) := by
  intro i hi
  rw [MiddleMasks.add, at_plus, ha i hi, hb i hi]
  rfl

theorem Reads.sub (ha : Reads p a u) (hb : Reads p b v) :
    Reads p (MiddleMasks.sub a b) (u - v) := by
  intro i hi
  rw [MiddleMasks.sub, at_diff, ha i hi, hb i hi]
  rfl

theorem Reads.rev (ha : Reads p a u) : Reads p (MiddleMasks.rev a) (backward u) := by
  intro i hi
  rw [MiddleMasks.rev, ha _ (Nat.mod_lt _ (by decide)), time_neg hi]
  rfl

private theorem at_shift {i j : ℕ} (hp : p < w) (hi : i < 29) (hj : j < 29) :
    (get w (29 - j) (collect w (fun l => b (l % 29)) 58)).atBit (i * w + p) =
      (b ((29 + i - j) % 29)).atBit p := by
  rw [at_get, coeff, ← Nat.add_assoc, ← Nat.add_mul,
    show 29 - j + i = 29 + i - j by omega, ← coeff, coeff_collect hp (by omega)]

theorem Reads.mul (hp : p < w) (ha : Reads p a u) (hb : Reads p b v) :
    Reads p (MiddleMasks.mul w a b) (convolution u v) := by
  intro i hi
  rw [MiddleMasks.mul, at_get, coeff, product, at_total, convolution, ← time_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj' := Finset.mem_range.mp hj
  rw [at_times, ← coeff, coeff_broadcast hp hi, ha _ hj', at_shift hp hi hj',
    hb _ (Nat.mod_lt _ (by decide)), time_sub hj']

end ConductorDescent.MiddleMasks
