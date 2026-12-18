module

public import ConductorDescent.Applications.SoloCounts

/-!
# The one-row system in time order

Use all fourteen linear skews and the first five quadratic
lags. The selected signs have exactly five negative entries.
-/

public section

namespace ConductorDescent.Solo

open Motion Refinement DigitCheck

/-- Retain the signed indicator of M. -/
@[expose]
def selectedSign (M : ℕ → Bool) (z : Word) (i : ℕ) : ZMod 5 := if M i then z i else 0

/-- The negative entries on the selected support. -/
@[expose]
def negativeOn (M : ℕ → Bool) (z : Word) (i : ℕ) : Bool := M i && decide (z i = -1)

/-- A necessary system in the unknown signs. -/
structure Input (M : ℕ → Bool) (z : Word) : Prop where
  binary : ∀ i < 29, z i = 1 ∨ z i = -1
  amount : count (negativeOn M z) 29 = 5
  linear : ∀ t < 14,
    ∑ i ∈ Finset.range 29, (if M i then 0 else
      (selectedSign M z ((i + t + 1) % 29) - selectedSign M z ((29 + i - (t + 1)) % 29)) * z i) = 0
  quadratic : ∀ t < 5,
    ∑ i ∈ Finset.range 29,
      compareEdge (M i) (M ((i + t + 1) % 29)) (z i) (z ((i + t + 1) % 29)) = 0

variable {U : Heights} {b e : Bool}

private theorem selected (U : Heights) (b e : Bool) :
    negativeOn (positions U b) (fun i => label b e (U (time i))) =
      fun i => positions U b i && (high (U (time i)) == !e) := by
  funext i
  rw [negativeOn, positions, label]
  cases chosen b (U (time i)) <;> cases high (U (time i)) <;> cases e <;> decide

theorem input (hu : FourCodes U) (hs : Separate U) (hn : population U b (!e) = 5) :
    Input (positions U b) (fun i => label b e (U (time i))) := by
  constructor
  · intro i _
    rw [label]
    split <;> simp
  · rw [selected]
    exact hn
  · intro t ht
    have hh := hs.linear hu b e (time (t + 1))
    rw [← time_sum] at hh
    apply Eq.trans _ hh
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [positions, selectedSign, kept, Nat.add_assoc i t 1, time_add,
      time_sub (show t + 1 < 29 by omega)]
  intro t _
  have hh := hs.quadratic hu b e (time (t + 1))
  rw [← time_sum] at hh
  apply Eq.trans _ hh
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [positions, Nat.add_assoc i t 1, time_add]

end ConductorDescent.Solo
