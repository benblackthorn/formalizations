module

public import ConductorDescent.Applications.SoloInput
public import ConductorDescent.Applications.SoloPositions

/-!
# The fourteen skew rows

At every sign choice the columns are indexed only by the
sites of the other class. Pack all choices into the same
elimination.
-/

public section

namespace ConductorDescent.Solo

open Motion Refinement DigitCheck

/-- All choices of five negative signs on the selected sites. -/
@[expose]
def zsign (M : ℕ → Bool) (k i : ℕ) : Lanes :=
  OddCatalog.small (fun j => if M j then
    ⟨DigitCheck.mask (weightCard k 5), 0, chooseMask k 5 (count M j)⟩ else blank) i

/-- The skew at lag t+1. -/
@[expose]
def eqn (M : ℕ → Bool) (k t : ℕ) : Lanes :=
  collect (weightCard k 5) (fun i =>
    let j := pos (other M) i 29
    diff (zsign M k ((j + t + 1) % 29)) (zsign M k ((29 + j - (t + 1)) % 29))) (29 - k)

/-- The other signs, in order. -/
@[expose]
def freeSigns (M : ℕ → Bool) (z : Word) : Word := fun j => z (pos (other M) j 29)

/-- A position with the specified negative subset. -/
structure Choice (M : ℕ → Bool) (z : Word) (k p : ℕ) : Prop where
  data : Input M z
  length : count M 29 = k
  bound : p < weightCard k 5
  read : ∀ i < 29, M i = true →
    (chooseMask k 5 (count M i)).testBit p = decide (z i = -1)

variable {M : ℕ → Bool} {z : Word} {i k p : ℕ}

theorem Input.choice (h : Input M z) (hk : count M 29 = k) : ∃ p, Choice M z k p := by
  have hh := coverage (n := 29) (M := M) (A := negativeOn M z)
    (fun _ _ he => by simp [negativeOn] at he; exact he.1)
  rw [h.amount, hk] at hh
  obtain ⟨p, hp, hq⟩ := hh
  refine ⟨p, h, hk, hp, fun i hi hm => ?_⟩
  rw [hq _ hi hm, negativeOn, hm, Bool.true_and]

theorem Choice.at_sign (h : Choice M z k p) (hi : i < 29) :
    (zsign M k i).atBit p = selectedSign M z i := by
  rw [zsign, OddCatalog.small_eq, selectedSign]
  split
  · rename_i hm
    simp only [Lanes.atBit, mask_bit h.bound, Nat.zero_testBit, h.read i hi hm]
    rcases h.data.binary i hi with he | he <;> rw [he] <;> decide
  exact at_blank _

theorem Choice.solve (h : Choice M z k p) :
    Satisfies (weightCard k 5) p (29 - k) 14 (eqn M k) (freeSigns M z) := by
  intro t ht
  let g (i : ℕ) :=
    (selectedSign M z ((i + t + 1) % 29) - selectedSign M z ((29 + i - (t + 1)) % 29)) * z i
  have he : ∑ j ∈ Finset.range (29 - k), g (pos (other M) j 29) = 0 := by
    rw [← h.length, ← count_other, ← selected_sum]
    apply Eq.trans _ (h.data.linear t ht)
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [other]
    cases M i <;> rfl
  rw [score]
  apply Eq.trans _ he
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [eqn, coeff_collect h.bound (Finset.mem_range.mp hi), at_diff,
    h.at_sign (Nat.mod_lt _ (by decide)), h.at_sign (Nat.mod_lt _ (by decide))]
  rfl

end ConductorDescent.Solo
