module

public import ConductorDescent.Applications.FoldedRestore
public import ConductorDescent.Applications.SparseResult
public import ConductorDescent.Applications.SparseSearch

/-!
# Testing the oriented restorations

Use the same linear combinations as in the nonsymmetric case,
but choose the common sites separately on either side of zero.
-/

public section

namespace ConductorDescent.Folded

open Triples OddCatalog

open Unequal (item anchor up down Test)
open SparseRows (scan row readColumn zero_attained)
open Progression (Coeffs)

/-- Check each stored linear combination for nonvanishing on signs. -/
@[expose]
def check (a w m j k : ℕ) (c : List (List Nat)) : Bool :=
  let q := count w m j k
  let H := together a w m j k
  let A := repeated a w m j k anchor
  let X := merge (repeated a w m j k up) H
  let Z := merge (repeated a w m j k down) H
  scan q (row q A X Z (readColumn c)) 59 0 == 0

/-- A checked range, with bounds for both site counts. -/
@[expose]
def Closed (a w m j k : ℕ) : Prop :=
  w ≤ width ∧ w * Solo.weightCard m j ≤ width ∧ ∃ c, check a w m j k c = true

variable {a w p m j k r : ℕ} {A P Q G : Part} {u v : Coeffs}

theorem Closed.excludes (hc : Closed a w m j k) (hp : p < w)
    (he : item (a + p) = (A, P, Q)) (hf : Unequal.fixed.testBit (a + p) = true)
    (hn : (A ∪ P ∪ Q)ᶜ.card = 2 * m) (hs : G ⊆ (A ∪ P ∪ Q)ᶜ)
    (hg : G.card = k) (hl : (lower G).card = j)
    (h : Test A (P ∪ G) (Q ∪ G) u v r) : False := by
  obtain ⟨hw, hw', c, hc⟩ := hc
  obtain ⟨t, ht, ha, hx, hz⟩ := restoration hp hw hw' he hf hn hs hg hl
  rw [← ha, ← hx, ← hz] at h
  have hi := zero_attained ht h (readColumn c)
  rw [check, beq_iff_eq] at hc
  rw [hc, Nat.zero_testBit] at hi
  contradiction

end ConductorDescent.Folded
