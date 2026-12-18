module

public import Mathlib.Data.ZMod.Basic

/-!
# The two rows on nineteen sites

The entry at a site is a digit modulo five. Reverse the time
coordinate in the second row, so the two first moments will
agree. This leaves a minus sign on its lag in the test below.
-/

public section

namespace ConductorDescent.Nineteen

/-- A digit word on the additive time group. -/
abbrev Word := ZMod 19 → ZMod 5

/-- All positions of one digit. -/
@[expose]
def sites (u : Word) (d : ZMod 5) := Finset.univ.filter fun i => u i = d

/-- Number of transitions which increase the digit by d. -/
@[expose]
def hist (u : Word) (t : ZMod 19) (d : ZMod 5) : ℕ :=
  ∑ i, if u (i + t) - u i = d then 1 else 0

/-- A physical row has three zeros and four of each other digit. -/
@[expose]
def Flat (u : Word) : Prop :=
  ∀ d, (sites u d).card + (if d = 0 then 1 else 0) = 4

/-- The two rows have complementary transition counts. -/
@[expose]
def Paired (u v : Word) : Prop :=
  ∀ t, t ≠ 0 → ∀ d, hist u t d + hist v (-t) d + (if d = 0 then 2 else 0) = 8

/-- Signed first and second moments use these sums over the time group. -/
@[expose]
def moment (u : Word) (r : ℕ) (d : ZMod 5) : ZMod 19 :=
  ∑ t : ZMod 19, t ^ r * (hist u t d : ZMod 19)

/-- The sum of the positions of a given digit. -/
@[expose]
def centre (u : Word) (d : ZMod 5) : ZMod 19 := ∑ i ∈ sites u d, i

/-- The sum of the squares of the positions of a given digit. -/
@[expose]
def squares (u : Word) (d : ZMod 5) : ZMod 19 := ∑ i ∈ sites u d, i ^ 2

variable {u : Word} {i : ZMod 19} {d : ZMod 5}

theorem site_iff : i ∈ sites u d ↔ u i = d := by
  simp [sites]

theorem Flat.card (h : Flat u) (d : ZMod 5) :
    ((sites u d).card : ZMod 19) = 4 - if d = 0 then 1 else 0 := by
  rw [eq_sub_iff_add_eq]
  simpa only [Nat.cast_add, Nat.cast_ite, Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using
    congrArg (Nat.cast : ℕ → ZMod 19) (h d)

end ConductorDescent.Nineteen
