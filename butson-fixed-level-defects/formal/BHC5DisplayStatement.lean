module

public import BHT4DisplayStatement
public import BHP8ScaleConstants

public section

open scoped Butson.DisplayNumerals

noncomputable section
namespace BHC5Printed
open Filter
open scoped Topology ComplexConjugate BigOperators
open Butson.OrderedFive.Display (Slot board)
open Butson.SheetMeasure
open BHT4Printed (C G dimension)

/-- An order-ten label and a Fourier residue at each position of the tensor word. -/
abbrev Word (q r : ℕ) := Fin r → Slot × ZMod q

export BHPrintedPair.P8 (positive)

/-- Ordinary powers of the displayed seed tensored with the positive Fourier matrix. -/
@[expose] def ordinary (q : ℕ) (r : ℕ) :
    Matrix (Word q r) (Word q r) ℂ :=
  Matrix.of fun i j => ∏ t : Fin r,
    (board (i t).1 (j t).1 * positive q ^ ((i t).2 * (j t).2).val)

/-- Constant anchor word at the origin of both tensor factors. -/
@[expose] def first (q r : ℕ) : Word q r := fun _ => ((false, 0), 0)

variable {I : Type} [Fintype I] [DecidableEq I]

/-- Root-of-unity entries and the scaled row Gram identity at level `k`. -/
@[expose] def butson (k : ℕ) (A : Matrix I I ℂ) : Prop :=
  (∀ i j, A i j ^ k = 1) ∧
    ∀ i l, (∑ j, A i j * conj (A l j)) =
      if i = l then (Fintype.card I : ℂ) else 0

/-- Positive Butson levels attained by multiplying rows and columns by unit phases. -/
@[expose] def levels (A : Matrix I I ℂ) : Set ℕ :=
  {k | 0 < k ∧ ∃ u v : I → ℂ,
    (∀ i, u i * conj (u i) = 1) ∧ (∀ j, v j * conj (v j) = 1) ∧
    butson k (Matrix.of fun i j => u i * A i j * v j)}

/-- Rescaled dephased share at half the joint and cyclic dimension difference. -/
@[expose] def share {ι : ℕ → Type} [∀ r, Fintype (ι r)]
    (A : ∀ r, Matrix (ι r) (ι r) ℂ) (a : ∀ r, ι r) (b : ℝ) : Prop :=
  Tendsto (fun r : ℕ =>
    (r : ℝ) ^ (((dimension G : ℝ) - (dimension C : ℝ)) / 2) *
      (((CurveRows.defects (A r) (a r)).2 : ℝ) /
       ((CurveRows.defects (A r) (a r)).1 : ℝ))) atTop (𝓝 b)

/-- Corollary 5 with the seed coefficient divided by a positive divisor of each Fourier order. -/
@[expose] def statement : Prop :=
  ∃ bH : ℝ, 0 < bH ∧
    share (ι := BHT4Printed.Word) BHT4Printed.power BHT4Printed.first bH ∧
    ∀ (q : ℕ) [NeZero q], 5 ∣ q →
      ∃ m : ℕ, 0 < m ∧ m ∣ q ∧
        (∀ r : ℕ, 0 < r → IsLeast (levels (ordinary q r)) q) ∧
        share (ι := Word q) (ordinary q) (first q) (bH / (m : ℝ))

end BHC5Printed
