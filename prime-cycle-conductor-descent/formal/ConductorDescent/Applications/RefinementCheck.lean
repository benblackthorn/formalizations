module

public import ConductorDescent.Applications.RefinementTests

/-!
# Correctness of the signed-mask test

The numerical checks cover all sign choices at all assigned
positions of the batch. The sixteen systems attached to each
mask are consecutive.
-/

public section

namespace ConductorDescent.Refinement

open Motion

open DigitCheck

/-- Consecutive systems in the sixteen choices per address. -/
@[expose]
def series (a l : ℕ) : Batch := ⟨l, fun i => (a + i) / 16, fun i => (a + i) % 16⟩

/-- An interval of settled systems. -/
@[expose]
def Interval (a l : ℕ) : Prop :=
  ∀ i, a ≤ i → i < a + l → Settled (i / 16) (i % 16)

variable {a l k d p : ℕ} {B : Batch}

theorem settled_at (h : checked B d = true) (hp : p < B.width) :
    Settled (B.row p) (B.code p) := by
  simp only [checked, Bool.and_eq_true, beq_iff_eq] at h
  intro u v hs
  obtain ⟨o, ho, hx⟩ := hs.recover hp h.1.1 h.1.2
  let X := samples B d
  let q := o * B.width + p
  have hh : ¬(differs X 0 ||| differs X 29).testBit q = true := by
    intro ha
    have hb := congrArg (fun z : ℕ => z.testBit q) h.2
    change ((differs X 0 ||| differs X 29) &&& invalid B d X).testBit q =
      (differs X 0 ||| differs X 29).testBit q at hb
    rw [Nat.testBit_and, ha, Bool.true_and] at hb
    exact hs.valid hp ho hx hb
  rw [Nat.testBit_or, Bool.or_eq_true, not_or] at hh
  have ha (i) (hi : i < 58) : join u v i ^ 2 = 0 ∨ join u v i ^ 2 = 1 := by
    rw [hs.support i hi]
    split <;> simp
  constructor
  · apply same_sign hh.1
    · intro i hi
      rw [Nat.zero_add]
      change coeff B.width p o (samples B d i) = _
      rw [hx _ (by omega), join, ite_eq_left hi]
    intro i hi
    simpa only [join, ite_eq_left hi] using ha i (by omega)
  apply same_sign hh.2
  · intro i hi
    change coeff B.width p o (samples B d (29 + i)) = _
    rw [hx _ (by omega), join, ite_eq_right (by omega), Nat.add_sub_cancel_left]
  intro i hi
  simpa only [join, ite_eq_right (show ¬29 + i < 29 by omega), Nat.add_sub_cancel_left] using
    ha (29 + i) (by omega)

theorem interval (h : checked (series a l) d = true) : Interval a l := by
  intro i hi hi'
  have hp : i - a < (series a l).width := by change i - a < l; omega
  simpa only [series, Nat.add_sub_of_le hi] using settled_at h hp

theorem Interval.append (h : Interval a l) (g : Interval (a + l) k) :
    Interval a (l + k) := by
  intro i hi hi'
  rcases lt_or_ge i (a + l) with he | he
  · exact h i hi he
  exact g i he (by omega)

end ConductorDescent.Refinement
