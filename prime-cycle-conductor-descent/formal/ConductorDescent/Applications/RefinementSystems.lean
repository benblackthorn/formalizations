module

public import ConductorDescent.Applications.RefinementProjection
public import ConductorDescent.Applications.DigitTimes

/-!
# Sixteen systems for each opposite pair of masks

The low two code bits select the time orientations. The other
two identify the classes where a split is permitted. The sign
for each projector is determined by its own orientation.
-/

public section

namespace ConductorDescent.Refinement

open Motion

open DigitCheck

/-- Choose the permitted split class in the indicated row. -/
@[expose]
def which (c : ℕ) (b : Bool) : Bool := c.testBit (2 + b.toNat)

/-- Change the relative sign on a reversed projection. -/
@[expose]
def adjust (c : ℕ) (a : Bool) : ℕ := c % 4 + 4 * (direction c a).toNat

/-- A physical coordinate lies outside the chosen support. -/
@[expose]
def missing (n c j : ℕ) : Bool :=
  (if 29 ≤ j then yBit n (j % 29) else xBit n (j % 29)) ^^ which c (decide (29 ≤ j))

/-- Two projected equations and the prescribed support. -/
structure System (n c : ℕ) (u v : ResidueWord) : Prop where
  support : ∀ j < 58, (join u v j) ^ 2 = if missing n c j then 0 else 1
  equations : ∀ a, convolution (projector a)
    (discrepancy (height n (adjust c a) false) (height n (adjust c a) true) u v
      (direction (adjust c a) a)) = 0

/-- Every solution is constant on each of the two supports. -/
@[expose]
def Settled (n c : ℕ) : Prop :=
  ∀ u v, System n c u v → Constant u ∧ Constant v

private theorem choices (b c r s : Bool) :
    ∃ d < 16, which d false = b ∧ which d true = c ∧
      direction (adjust d false) false = r ∧ relative (adjust d false) = factor r ∧
      direction (adjust d true) true = s ∧ relative (adjust d true) = factor s := by
  refine ⟨r.toNat + 2 * s.toNat + 4 * b.toNat + 8 * c.toNat, ?_⟩
  cases b <;> cases c <;> cases r <;> cases s <;> decide

variable {n : ℕ} {U V : Heights} {b c e f : Bool}

private theorem square (b e : Bool) (x : ℤ) :
    weight b e x ^ 2 = if low x ^^ b then 0 else 1 := by
  rw [weight]
  cases low x <;> cases b <;> cases high x <;> cases e <;> decide

private theorem valid (hx : oddSites U = leftMask n) (hy : oddSites V = rightMask n)
    (d : ℕ) (hb : which d false = b) (hc : which d true = c)
    (j : ℕ) (hj : j < 58) :
    join (signedMask U b e) (signedMask V c f) j ^ 2 = if missing n d j then 0 else 1 := by
  have h (W : Heights) (i : ℕ) : low (W (time i)) = decide ((i : ZMod 29) ∈ oddSites W) := by
    rw [Bool.eq_iff_iff, low, decide_eq_true_iff, decide_eq_true_iff, odd_mem, Int.odd_iff]
    rfl
  rw [join, missing]
  split
  · have hl : j < 29 := by omega
    simp [show ¬29 ≤ j by omega, signedMask, square, h, hx, leftMask, hb, Nat.mod_eq_of_lt hl,
      ZMod.val_natCast_of_lt hl]
  have hl : j - 29 < 29 := by omega
  simp [show 29 ≤ j by omega, signedMask, square, h, hy, rightMask, hc, -Nat.cast_sub,
    show j % 29 = j - 29 by omega, ZMod.val_natCast_of_lt hl]

theorem simple_of_settled (h : ∀ d < 16, Settled n d)
    (hu : FourCodes U) (hv : FourCodes V) (hx : oddSites U = leftMask n)
    (hy : oddSites V = rightMask n) (hs : Simple U b e) (ht : Simple V c f)
    (hc : Counts 4 U V) : Unsplit 4 U ∧ Unsplit 4 V := by
  have he := equations hu hv hs ht hc
  rw [parity_eq, parity_eq, hx, hy] at he
  obtain ⟨r, hr⟩ := he.projected false
  obtain ⟨s, hw⟩ := he.projected true
  obtain ⟨d, hd, hb, hg, hr', hr'', hw', hw''⟩ := choices b c r s
  have hz : System n d (signedMask U b e) (signedMask V c f) := by
    refine ⟨valid hx hy d hb hg, ?_⟩
    rintro (_ | _)
    · simp only [height, Bool.false_eq_true, ite_false, ite_true, hr', hr'']; exact hr
    simp only [height, Bool.false_eq_true, ite_false, ite_true, hw', hw'']; exact hw
  have hi := h d hd _ _ hz
  exact ⟨hs.unsplit hu hi.1, ht.unsplit hv hi.2⟩

end ConductorDescent.Refinement
