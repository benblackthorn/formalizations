module

public import Order25UnionMerge
public import Order25LinesAverage
public import Mathlib.Data.Fintype.Sum
import Order25ActorIdentity
import Mathlib.Data.Fintype.EquivFin

/-! Give an injective numbering of the ordinary classes on the two sides. -/

public section

noncomputable section
namespace Order25.RowIncidence.Physical
open scoped Classical
open Geometry.CountAct (halves)

/-- Preferred ordinary classes that are unchanged by transposition. -/
abbrev Tied (r : OrdCode → ℕ) := {x : Wide r // rotate x.val = x.val}
/-- Preferred classes that change under transposition. -/
abbrev Lower (r : OrdCode → ℕ) := {x : Wide r // ¬ rotate x.val = x.val}
/-- Ordinary classes ranked strictly above their transposes. -/
abbrev Higher (r : OrdCode → ℕ) := {x : OrdCode // ¬ r x ≤ r (rotate x)}

variable (r : OrdCode → ℕ)

/-- Identify each fixed class with itself among the preferred representatives. -/
def tied : Immobile ≃ Tied r where
  toFun x := ⟨⟨x.val,by rw [x.property]⟩,x.property⟩
  invFun x := ⟨x.val.val,x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- For an injective ranking, transpose exchanges the lower and higher classes of each pair. -/
def mirrorPairs (hi : Function.Injective r) : Lower r ≃ Higher r where
  toFun x := ⟨rotate x.val.val,by
    intro e
    rw [rotate_twice] at e
    exact x.property (hi (Nat.le_antisymm e x.val.property))⟩
  invFun x := by
    have e : r (rotate x.val) < r x.val := Nat.lt_of_not_ge x.property
    refine ⟨⟨rotate x.val,?_⟩,?_⟩
    · rw [rotate_twice]
      exact Nat.le_of_lt e
    · change ¬ rotate (rotate x.val) = rotate x.val
      rw [rotate_twice]
      intro h
      exact (Nat.ne_of_lt e) (congrArg r h.symm)
  left_inv x := Subtype.ext (Subtype.ext (rotate_twice x.val.val))
  right_inv x := Subtype.ext (rotate_twice x.val)

theorem doubled (hi : Function.Injective r) :
    2 * Fintype.card (Wide r) = Fintype.card OrdCode + Fintype.card FixedRows := by
  have a := Fintype.card_congr (halves (fun x : OrdCode => r x ≤ r (rotate x)))
  have b := Fintype.card_congr (halves (fun x : Wide r => rotate x.val = x.val))
  rw [Fintype.card_sum] at a b
  change Fintype.card (Wide r) + Fintype.card (Higher r) = Fintype.card OrdCode at a
  change Fintype.card (Tied r) + Fintype.card (Lower r) = Fintype.card (Wide r) at b
  have c := Fintype.card_congr (mirrorPairs r hi)
  have d := Fintype.card_congr (fixedEquiv.trans (tied r))
  omega

/-- An injective numbering of the ordinary classes in the union by a finite initial segment. -/
def serial (x : OrdCode) : ℕ := (Fintype.equivFin OrdCode x).val

theorem serial_injective : Function.Injective serial := by
  intro x y e
  exact (Fintype.equivFin OrdCode).injective (Fin.ext e)

end Order25.RowIncidence.Physical
