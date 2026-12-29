module

public import Cyc22EraseLiveResidues

public section

noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.LiveFour.Deck
open scoped BigOperators Classical
open Split.Dyad (chi chi_add)

/-- Constancy of the convolution determinant of the signed corner. -/
abbrev FlatCost (M : Finset Key) (I H : Suit) : Prop :=
  ∀ t, bands (signedCorner M I H) I H t = bands (signedCorner M I H) I H 0

/-- Two surviving assignments of a row and an ordered pair of faces. -/
abbrev Survivor (n : Fin 5) (I H : Suit) : Prop :=
  (n = 0 ∧ I.keys = (face 0).keys ∧ H.keys = (face 1).keys) ∨
  (n = 3 ∧ I.keys = (face 1).keys ∧ H.keys = (face 0).keys)

/-- Dichotomy between a surviving assignment and failure of a determinant test. -/
abbrev GateTest (n : Fin 5) (i j : Fin 4) (d : Key) : Prop :=
  let I := face i
  let H := (face j).scale d
  d ≠ 0 → (repeats I H = 2 ∨ repeats I H = 4) →
  Survivor n I H ∨ ¬ Sweep (row n) I H ∨ ¬ FlatCost (row n) I H

theorem necessary {q : ℂ} (hq : IsPrimitiveRoot q 22) {M : Finset Key} {I H : Suit}
    (zero : ticket (chi q) M I H = 0) : FlatCost M I H := by
  let p := bands (signedCorner M I H) I H
  have z : value (chi q) p = 0 := (image_ticket (chi_add hq) M I H).trans zero
  intro t
  simpa [Split.Trace.fold] using Split.Trace.same_fold hq p (fun j => j) z t

theorem picked {q : ℂ} (hq : IsPrimitiveRoot q 22) (n : Fin 5) (i j : Fin 4) (d : Key)
    (nz : d ≠ 0) {V : Finset G} (live : Live q (rows (row n)) V)
    (cols : Fields V (face i) ((face j).scale d))
    (kind : (Split.paired V).card = 2 ∨ (Split.paired V).card = 4)
    (gate : GateTest n i j d) :
    (n = 0 ∧ Fields V (face 0) (face 1)) ∨ (n = 3 ∧ Fields V (face 1) (face 0)) := by
  have choices : ∀ r : Fin 5, 0 ∉ row r ∧ 1 ∉ row r := by decide
  have zero := vanishing hq (choices n).1 (choices n).2 live cols (faces i)
  rw [← retained cols] at kind
  rcases gate nz kind with bad|bad|bad
  · rcases bad with ⟨a,b,c⟩|⟨a,b,c⟩
    · exact Or.inl ⟨a,cols.1.trans b,cols.2.trans c⟩
    · exact Or.inr ⟨a,cols.1.trans b,cols.2.trans c⟩
  · exact (bad (required hq zero)).elim
  · exact (bad (necessary hq zero)).elim

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.LiveFour.Deck
end
