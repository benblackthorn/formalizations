module

public import BHP12OrdinaryWords
public import Mathlib.SetTheory.Cardinal.Finite

import BHP12CoupledFive

public section

/- Equality of images uses equality of fibres on the very same word
   domain. No count inferred from a many-to-one parametrization. -/
noncomputable section

namespace Butson.DirectionLaw.Optimizer.Monomial
open Butson.DirectionLaw.Exceptional.Words (Letter)

/-- Choose a preimage of a value in the range of the first map. -/
private def pick {I X : Type} (f : I → X) (x : ↥(Set.range f)) : I :=
  Classical.choose x.property

private theorem recover {I X : Type} (f : I → X) (x : ↥(Set.range f)) :
    f (pick f x) = x.val := Classical.choose_spec x.property

/-- Map a value of the first function to the second function at its chosen preimage. -/
private def send {I X Y : Type} (f : I → X) (g : I → Y) (x : ↥(Set.range f)) :
    ↥(Set.range g) := ⟨g (pick f x),pick f x,rfl⟩

private theorem size_by_fibres {I X Y : Type} (f : I → X) (g : I → Y)
    (e : ∀ i j, f i = f j ↔ g i = g j) :
    Nat.card ↥(Set.range f) = Nat.card ↥(Set.range g) := by
  refine Nat.card_congr ⟨send f g,send g f,?_,?_⟩
  · intro x
    apply Subtype.ext
    change f (pick g (send f g x)) = x.val
    exact ((e _ (pick f x)).mpr (recover g (send f g x))).trans (recover f x)
  · intro y
    apply Subtype.ext
    change g (pick f (send g f y)) = y.val
    exact ((e _ (pick g y)).mp (recover f (send g f y))).trans (recover g y)

/-- Word of the indicated length containing only the identity twist. -/
@[expose] def ones : ℕ → List Letter
  | 0 => []
  | n+1 => ⟨1,by decide⟩ :: ones n

theorem repeated (π : Family 5) (n : ℕ) : word π (ones n) = (turn π)^[n] := by
  have slide (m : ℕ) (z : Address) :
      turn π ((turn π)^[m] z) = (turn π)^[m] (turn π z) := by
    induction m generalizing z with
    | zero => rfl
    | succ m ih => exact ih (turn π z)
  induction n with
  | zero => rfl
  | succ n ih =>
    funext z
    change act π (Modes.Quintic.physicalUnit ⟨1,by decide⟩) (word π (ones n) z) =
      (turn π)^[n] (turn π z)
    rw [Modes.Quintic.physicalUnit_one]
    change turn π (word π (ones n) z) = (turn π)^[n] (turn π z)
    rw [ih,slide]

/-- Cardinality of the cyclic image of the untwisted rectangle operator. -/
def oneSize (π : Family 5) : ℕ :=
  Nat.card ↥(Set.range (fun n : ℕ => product π (ones n)))

/-- Cardinality of the full word image of the four twisted rectangle operators. -/
def allSize (π : Family 5) : ℕ := Nat.card ↥(Set.range (product π))

theorem physical_sizes (π : Family 5) :
    oneSize π = cyclic π ∧ allSize π = joint π := by
  constructor
  · apply size_by_fibres (fun n : ℕ => product π (ones n)) (fun n : ℕ => (turn π)^[n])
    intro i j
    rw [← repeated π i,← repeated π j]
    exact (equality π (ones i) (ones j)).symm
  · exact size_by_fibres (product π) (word π) (fun i j => (equality π i j).symm)

theorem ordinary_sizes {π τ : Family 5} (h : Ordinary (board π) (board τ)) :
    cyclic π = cyclic τ ∧ joint π = joint τ := by
  constructor
  · apply size_by_fibres (fun n : ℕ => (turn π)^[n]) (fun n : ℕ => (turn τ)^[n])
    intro i j
    rw [← repeated π i,← repeated π j,← repeated τ i,← repeated τ j]
    exact same_words h (ones i) (ones j)
  · exact size_by_fibres (word π) (word τ) (same_words h)

end Butson.DirectionLaw.Optimizer.Monomial
