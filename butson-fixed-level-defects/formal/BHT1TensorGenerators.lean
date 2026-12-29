module

public import BHT1TensorStatement
public import BHT1LiteralGroup

public section

namespace BHT1TensorStatement.Solution

open Butson.TensorScale
open Butson.SheetMeasure.Physical (Balanced)

variable {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
variable {k : ℕ} [NeZero k] {ξ : ℂ} (H : Matrix I I ℂ)
variable (hz : IsPrimitiveRoot ξ k) (ht : ∀ i j, H i j ^ k = 1) (h : Balanced H)

theorem at_unit (u : (ZMod k)ˣ) :
    direction H u = (Literal.letter H hz ht h u).val := by
  change direction H u = Butson.SheetMeasure.rectangle
    (Butson.SheetMeasure.Cyclo.twist H u)
  unfold direction Butson.SheetMeasure.rectangle
    Butson.SheetMeasure.Cyclo.twist; rfl

theorem all_generators :
    generators k H = Set.range (Literal.letter H hz ht h) := by
  apply Set.ext
  intro x
  constructor
  · rintro ⟨u, e⟩
    exact ⟨u, Subtype.ext ((at_unit H hz ht h u).symm.trans e.symm)⟩
  · rintro ⟨u, rfl⟩
    exact ⟨u, (at_unit H hz ht h u).symm⟩

theorem same_joint : joint k H = Literal.joint H hz ht h := by
  unfold joint Literal.joint Butson.SheetMeasure.Physical.words
  rw [all_generators H hz ht h]

theorem first_generators :
    firstSet k H (Literal.joint H hz ht h) = {Literal.liftLetter H hz ht h 1} := by
  apply Set.ext
  intro x
  constructor
  · intro e
    change x.val.val = direction H (1 : (ZMod k)ˣ) at e
    change x = Literal.liftLetter H hz ht h 1
    have ex : x.val = Literal.letter H hz ht h 1 :=
      Subtype.ext (e.trans (at_unit H hz ht h 1))
    exact Subtype.ext (ex.trans (Literal.liftLetter_for_readback H hz ht h 1).symm)
  · intro e
    change x = Literal.liftLetter H hz ht h 1 at e
    subst x
    have ev := congrArg (fun z : Literal.Ambient I => z.val)
      (Literal.liftLetter_for_readback H hz ht h 1)
    exact ev.trans (at_unit H hz ht h 1).symm

theorem same_cyclic :
    cyclic k H (Literal.joint H hz ht h) = Literal.cyclic H hz ht h := by
  unfold cyclic
  rw [Literal.cyclic_for_readback H hz ht h, first_generators H hz ht h]

end BHT1TensorStatement.Solution
