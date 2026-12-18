module

public import ConductorDescent.Applications.DigitSolved

/-!
# Checking the tails in pieces

A window contains consecutive normalized tails. Adjacent
windows concatenate, so separate calculations can verify
large projective spaces without packing them all at once.
-/

public section

namespace ConductorDescent.DigitCheck

/-- Keep positions below w, independently on every plane. -/
@[expose]
def trim (w : ℕ) (x : Lanes) : Lanes :=
  ⟨mask w &&& x.nz, mask w &&& x.two, mask w &&& x.neg⟩

/-- Restrict the projective enumeration to l entries beginning at a. -/
@[expose]
def window (w e a l j : ℕ) : Lanes := trim (w * l) (get w a (rays w e j))

/-- Exclusion of points on an interval of the projective enumeration. -/
@[expose]
def Excluded (w k e : ℕ) (Q : ℕ → Lanes) (a l : ℕ) : Prop :=
  ∀ p < w, ∀ o, a ≤ o → o < a + l → ∀ y z, Products (k + e) z y →
    Satisfies w p (triangle (k + e)) 32 Q z → TailAt w p o k e (rays w e) y → False

variable {w p q k e o m a l r t : ℕ} {Q A : ℕ → Lanes} {y : Word}

theorem at_trim (hp : p < w) (x : Lanes) : (trim w x).atBit p = x.atBit p := by
  simp only [trim, Lanes.atBit, Nat.testBit_and, mask_bit hp, Bool.true_and]

theorem TailAt.window (h : TailAt w p o k e (rays w e) y) (hp : p < w)
    (hl : a ≤ o) (hu : o < a + l) : TailAt w p (o - a) k e (DigitCheck.window w e a l) y := by
  intro i hi
  have ho : o - a < l := by omega
  rw [DigitCheck.window, coeff, at_trim (field_bound hp ho), at_get]
  rw [← h i hi, coeff, coeff, ← Nat.add_assoc, ← Nat.add_mul, Nat.add_sub_of_le hl]

theorem Excluded.append (h : Excluded w k e Q a l) (g : Excluded w k e Q (a + l) r) :
    Excluded w k e Q a (l + r) := by
  intro p hp o ho ho'
  rcases lt_or_ge o (a + l) with hl | hl
  · exact h p hp o ho hl
  exact g p hp o hl (by omega)

theorem Excluded.no_tail (h : Excluded w k e Q 0 l) (hl : space e ≤ l) (hp : p < w) :
    NoTail w p k e Q := by
  intro y z hz hs hy
  obtain ⟨o, ho, ha⟩ := hy.covers hp
  exact h p hp o (Nat.zero_le _) (by omega) y z hz hs ha

theorem excluded (hm : triangle k + m ≤ triangle (k + e))
    (h : examine w l k e m t Q (window w e a l) = true) :
    Excluded w k e Q a l := by
  intro p hp o ho ho' y z hz hs ha
  exact (ha.window hp ho ho').exam_fails hp (by omega) hz hs hm h

end ConductorDescent.DigitCheck
