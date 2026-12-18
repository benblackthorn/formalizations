module

public import ConductorDescent.Interval.PrismCollect

/-!
# The three populations of one colour

A single occurrence yields power one. Two occurrences
yield four or one according as their times agree or differ.
-/

public section

namespace ConductorDescent.Interval.Prism

universe u v

open Finset Digits

/-- The occurrences of one colour over all three times. -/
@[expose]
def profile (A : Grid) (i c : Fin 7) : Nine.Triple :=
  (A 1 (join i c), A (.ofAdd 1) (join i c), A (.ofAdd 2) (join i c))

/-- The two time values, with opposite directions. -/
@[expose]
def coeff (x : Nine.Triple) : R × R :=
  (x.1 + tau (.ofAdd 1) * ↑x.2.1 + tau (.ofAdd 2) * ↑x.2.2,
    x.1 + tau (.ofAdd 2) * ↑x.2.1 + tau (.ofAdd 1) * ↑x.2.2)

/-- Multiplicity of a colour. -/
@[expose]
def number (x : Nine.Triple) := x.1 + x.2.1 + x.2.2

/-- Detect a repeated time in a colour of multiplicity at most two. -/
@[expose]
def doubled (x : Nine.Triple) : Bool := decide (x.1 = 2 ∨ x.2.1 = 2 ∨ x.2.2 = 2)

theorem three (f : Nine.Three → R) : ∑ y, f y = f 1 + f (.ofAdd 1) + f (.ofAdd 2) := by
  rw [← (Multiplicative.ofAdd : Fin 3 ≃ Nine.Three).sum_comp f, Fin.sum_univ_three]
  rfl

theorem coeff_eq (A : Grid) (i c : Fin 7) :
    coeff (profile A i c) = (value A i c,dual A i c) := by
  simp only [coeff, profile, value, dual, three, inv_one, tau_one, one_mul]
  rfl

theorem norm_eq (x : Nine.Triple) (lo : 1 ≤ number x) (hi : number x ≤ 2) :
    power (coeff x) = 1 + if doubled x then 3 else 0 := by
  have h : ∀ a b c : Fin 3,
      let y := (a.val,b.val,c.val)
      1 ≤ number y → number y ≤ 2 →
      power (coeff y) = 1 + if doubled y then 3 else 0 := by decide +kernel
  rcases x with ⟨a,b,c⟩
  simp only [number] at hi
  exact h ⟨a,by omega⟩ ⟨b,by omega⟩ ⟨c,by omega⟩ lo hi

end ConductorDescent.Interval.Prism
