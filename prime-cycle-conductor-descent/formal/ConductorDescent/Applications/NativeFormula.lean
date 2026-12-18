module

public import ConductorDescent.Applications.NativeValues
import Mathlib.Tactic.Ring

/-!
# Checking a proposed first and second moment vector

Write a for the sum of the sites at digits one and four. Once a
and the two first moments are fixed, the four remaining class sums
are prescribed. Two square sums suffice for the second moments.
-/

public section

namespace ConductorDescent.Nineteen

private theorem twice_ten (x : ZMod 19) : 2 * 10 * x = x := by
  rw [show (2 : ZMod 19) * 10 = 1 by decide, one_mul]

theorem prescribed {r : Word} {a x y u v : ZMod 19} (h : Flat r) (hc : centre r 0 = 0)
    (h₁ : centre r 1 = (a-x)*10) (h₂ : centre r 2 = (-a-y)*10)
    (h₃ : centre r 3 = (-a+y)*10) (h₄ : centre r 4 = (a+x)*10)
    (hz : squares r 0 = 9*(2*a*a+x*x+y*y+u))
    (hp : squares r 1 + squares r 4 =
      18*(v+2*(centre r 1 * centre r 2 + centre r 2 * centre r 3 + centre r 3 * centre r 4))) :
    moment r 1 1 = x ∧ moment r 1 2 = y ∧ moment r 2 0 = u ∧ moment r 2 1 = v := by
  have ha : centre r 1 + centre r 4 = a := by
    rw [h₁, h₄]
    exact Eq.trans (b := 2 * 10 * a) (by ring) (twice_ten a)
  have hx : moment r 1 1 = x := by
    rw [h.linear, show (-1 : ZMod 5) = 4 by decide, h₄, h₁]
    exact Eq.trans (b := 2 * 10 * x) (by ring) (twice_ten x)
  have hy : moment r 1 2 = y := by
    rw [h.linear, show (-2 : ZMod 5) = 3 by decide, h₃, h₂]
    exact Eq.trans (b := 2 * 10 * y) (by ring) (twice_ten y)
  refine ⟨hx, hy, ?_, ?_⟩
  · rw [h.quadratic_zero hc, ha, hx, hy, hz, ← mul_assoc 2 9,
      show (2 : ZMod 19)*9 = -1 by decide]
    ring
  rw [h.quadratic_one hc, hp, show (18 : ZMod 19) = -1 by decide]
  ring

end ConductorDescent.Nineteen
