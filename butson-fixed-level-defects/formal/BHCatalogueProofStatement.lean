module

public import BHCatalogueDefs
public import BHC5CurveRows

/-! Interpret the order-eight row tests at the actual positive eighth root.
The hypotheses are intrinsic tests on one supplied exponent table. -/

public section

noncomputable section
namespace BHCatalogue

open BHPrintedPair.P8 (positive atFirst)
open Butson.SheetMeasure.CurveRows (attainable)

/-- The labelled complex matrix of an exponent table. -/
@[expose] def matrix (e : Board) : Matrix I I ℂ :=
  Matrix.of fun i j => positive 8 ^ (e i j).val

/-- Both axes of the exponent table vanish. -/
@[expose] def Dephased (e : Board) : Prop :=
  (∀ i, e i 0 = 0) ∧ ∀ j, e 0 j = 0

/-- Each difference residue occurs as often as its antipode. -/
@[expose] def Balanced (e : Board) : Prop :=
  ∀ i k, i < k → ∀ t : Fin 4,
    (Finset.univ.filter fun j => (e i j - e k j).val = t.val).card =
    (Finset.univ.filter fun j => (e i j - e k j).val = t.val + 4).card

/-- Alphabet divisibility with a witness of maximal order. -/
@[expose] def Level (e : Board) (d : ℕ) : Prop :=
  (d = 2 ∧ (∀ i j, 4 ∣ (e i j).val) ∧ ∃ i j, (e i j).val = 4) ∨
  (d = 4 ∧ (∀ i j, 2 ∣ (e i j).val) ∧ ∃ i j, (e i j).val % 4 = 2) ∨
  (d = 8 ∧ ∃ i j, (e i j).val % 2 = 1)

end BHCatalogue
end
