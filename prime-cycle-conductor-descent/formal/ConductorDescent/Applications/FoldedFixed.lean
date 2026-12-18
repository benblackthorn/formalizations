module

public import ConductorDescent.Applications.FoldedSites

/-!
# Reflection of the signed supports

Whenever the five-set anchor is fixed by reflection, it
contains zero and both signs are also fixed. This can be
checked column by column on the list of signed supports.
-/

public section

namespace ConductorDescent.Folded

open Triples OddCatalog

open Unequal (anchor up down fixed item)

/-- A violation of reflection in one of the twenty-nine columns. -/
def bad (f : ℕ → ℕ) := Plane.anyBit (fun j => f j ^^^ f ((28 * j) % 29)) 29

private theorem checked :
    fixed &&& anchor 0 = fixed ∧ fixed &&& bad anchor = 0 ∧
    fixed &&& bad up = 0 ∧ fixed &&& bad down = 0 := by decide +kernel

variable {i : ℕ} {f : ℕ → ℕ} {A P Q : Part}

private theorem reflects (h : fixed.testBit i = true) (he : fixed &&& bad f = 0) :
    flipSet (read f i) = read f i := by
  have ht : ¬(bad f).testBit i = true := by
    have hn := congrArg (fun x : ℕ => x.testBit i) he
    simpa [Nat.testBit_and, h] using hn
  ext x
  rw [flip_mem, mem_read, mem_read, (by decide : ∀ j : ZMod 29,
    (-j).val = 28 * j.val % 29) x]
  have hv : (f x.val).testBit i = (f (28 * x.val % 29)).testBit i := by
    by_contra hu
    apply ht
    rw [bad, Plane.anyBit_iff]
    refine ⟨x.val, x.val_lt, ?_⟩
    rw [Nat.testBit_xor]
    exact (by decide : ∀ a b : Bool, a ≠ b → (a ^^ b) = true) _ _ hu
  rw [hv]

theorem stable (he : item i = (A, P, Q)) (h : fixed.testBit i = true) :
    (0 : ZMod 29) ∈ A ∧ flipSet A = A ∧ flipSet P = P ∧ flipSet Q = Q := by
  rw [item, Prod.mk.injEq, Prod.mk.injEq] at he
  rw [← he.1, ← he.2.1, ← he.2.2]
  refine ⟨?_, reflects h checked.2.1, reflects h checked.2.2.1, reflects h checked.2.2.2⟩
  rw [mem_read, ZMod.val_zero]
  have hc := h
  rw [← checked.1, Nat.testBit_and, Bool.and_eq_true] at hc
  exact hc.2

theorem available (he : item i = (A, P, Q)) (h : fixed.testBit i = true) :
    (0 : ZMod 29) ∉ (A ∪ P ∪ Q)ᶜ ∧ flipSet (A ∪ P ∪ Q)ᶜ = (A ∪ P ∪ Q)ᶜ := by
  obtain ⟨hz, ha, hp, hq⟩ := stable he h
  refine ⟨by simp [hz], ?_⟩
  have hc : flipSet (A ∪ P ∪ Q)ᶜ = (flipSet A ∪ flipSet P ∪ flipSet Q)ᶜ := by
    ext j
    simp only [flip_mem, Finset.mem_compl, Finset.mem_union]
  rw [hc, ha, hp, hq]

end ConductorDescent.Folded
