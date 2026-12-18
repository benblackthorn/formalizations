module

public import ConductorDescent.Interval.PrismBundle

/-!
# Testing a bucket two positions at a time

The first two colours have one and two occurrences.
Fix their populations before generating the last five.
-/

public section

namespace ConductorDescent.Interval.Prism

universe u v

open Finset Digits

/-- Subtract the specified populations. -/
@[expose]
def remove (t x : Nine.Triple) : Nine.Triple :=
  (t.1-x.1,t.2.1-x.2.1,t.2.2-x.2.2)

/-- The tests for one choice of the first two columns. -/
@[expose]
def leading (t x y : Nine.Triple) : Bool :=
  let u := remove (remove (complement t) x) y
  (words u [2,2,2,2,2]).all fun l => audited (bucket t) (x::y::l)

/-- All the tests for a given triple. -/
@[expose]
def Checked (t : Nine.Triple) : Prop :=
  ∀ w ∈ tests t, audited (bucket t) w = true

theorem by_prefix {t : Nine.Triple}
    (h : ∀ x ∈ choices 1, ∀ y ∈ choices 2, leading t x y = true) :
    Checked t := by
  intro w hw
  change w ∈ words (complement t) [1,2,2,2,2,2,2] at hw
  rw [words] at hw
  obtain ⟨x,m,q⟩ := List.mem_flatMap.mp hw
  split at q
  · obtain ⟨v,hv,rfl⟩ := List.mem_map.mp q
    rw [words] at hv
    obtain ⟨y,n,e⟩ := List.mem_flatMap.mp hv
    split at e
    · obtain ⟨l,hl,rfl⟩ := List.mem_map.mp e
      exact List.all_eq_true.mp (h x m y n) l hl
    contradiction
  contradiction

end ConductorDescent.Interval.Prism
