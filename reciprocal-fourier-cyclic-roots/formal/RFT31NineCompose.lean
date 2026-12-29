module

public import RFT31NineOrbitDefinitions
import Mathlib.Algebra.Ring.Units

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.NinthRoster

theorem toggle_twice (a b : Bool) : toggle a (toggle a b) = b := by
  cases a <;> cases b <;> rfl

theorem toggle_comp (a b c : Bool) : toggle (toggle a b) c = toggle a (toggle b c) := by
  cases a <;> cases b <;> cases c <;> rfl

theorem orient_mul {A : Type*} [Ring A] (a b : Bool) (x y : A) :
    orient (toggle a b) (x * y) = orient a x * orient b y := by
  cases a <;> cases b <;> simp [orient, toggle]

theorem orient_unit {n : ℕ} (b : Bool) {x : ZMod n} (h : IsUnit x) :
    IsUnit (orient b x) := by
  cases b
  · exact h
  · exact h.neg

/-- Composition of the time, phase, swap, reversal and shift data of two moves. -/
abbrev follow (g h : Move) : Move where
  time := g.time * h.time
  phase := g.phase * h.phase
  swap := toggle g.swap h.swap
  reverse b := toggle (g.reverse (toggle h.swap b)) (h.reverse b)
  shift b := orient (g.reverse (toggle h.swap b)) g.time * h.shift b +
    g.shift (toggle h.swap b)

theorem act_follow (g h : Move) (x : Pair) :
    act (follow g h) x = act h (act g x) := by
  funext b j
  simp only [act, toggle_comp, orient_mul, mul_add, mul_assoc, add_assoc]
  rw [mul_left_comm]

theorem same_trans {x y z : Pair} (p : Same x y) (q : Same y z) : Same x z := by
  obtain ⟨g, hg, rfl⟩ := p
  obtain ⟨h, hh, rfl⟩ := q
  exact ⟨follow g h, ⟨hg.1.mul hh.1, hg.2.mul hh.2⟩, act_follow g h x⟩

end Legendre.Kary.Signed.Laurent.FourierNewton.NinthRoster
