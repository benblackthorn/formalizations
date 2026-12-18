module

public import ConductorDescent.Applications.DigitVerify

/-!
# Intervals of solved systems

Number a system by eight times its mask index plus its code.
A numerical verification on a block proves collapse throughout
the corresponding interval.
-/

public section

namespace ConductorDescent.DigitCheck

open Motion

/-- Consecutive systems in order of mask number and then code. -/
@[expose]
def block (a l : ℕ) : Batch := ⟨l, fun i => (a + i) / 8, fun i => (a + i) % 8⟩

/-- Every system with index in the given half-open interval collapses. -/
@[expose]
def Solved (a l : ℕ) : Prop :=
  ∀ i, a ≤ i → i < a + l → Collapse (i / 8) (i % 8)

variable {a l r k e m t : ℕ}

theorem Solved.append (h : Solved a l) (g : Solved (a + l) r) : Solved a (l + r) := by
  intro i hi hi'
  rcases lt_or_ge i (a + l) with hl | hl
  · exact h i hi hl
  exact g i hl (by omega)

theorem Solved.system (h : Solved a l) {n c : ℕ} (hc : c < 8)
    (hl : a ≤ n * 8 + c) (hu : n * 8 + c < a + l) : Collapse n c := by
  have he := h _ hl hu
  rwa [show (n * 8 + c) / 8 = n by omega, show (n * 8 + c) % 8 = c by omega] at he

theorem solved (hl : a + l ≤ 2616) (hm : triangle k + m ≤ triangle (k + e))
    (h : verify (block a l) k e m t = true) : Solved a l := by
  intro i hi hi'
  have hp : i - a < (block a l).width := by change i - a < l; omega
  have hn : (block a l).row (i - a) < 327 := by change (a + (i - a)) / 8 < 327; omega
  have he := collapse_of_verified hp hn hm h
  simpa only [block, Nat.add_sub_of_le hi] using he

theorem ordinary (hl : a + l ≤ 2616) (h : verify (block a l) 6 6 11 2 = true) :
    Solved a l := solved hl (by decide) h

end ConductorDescent.DigitCheck
