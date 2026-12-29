module

public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.Defs
public import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
public import Mathlib.LinearAlgebra.Span.Defs
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.RingTheory.RootsOfUnity.Complex
public import Mathlib.Topology.Algebra.Group.Subgroup
public import Mathlib.Topology.Algebra.Star.Unitary
public import Mathlib.Topology.Instances.Matrix

public section

/- Names keep the arithmetic side conditions of numerals stable when the
   statements are read together or as separate modules. -/
namespace Butson.DisplayNumerals

scoped instance (priority := high) digit2 : Nat.AtLeastTwo 2 := inferInstance
scoped instance (priority := high) digit3 : Nat.AtLeastTwo 3 := inferInstance
scoped instance (priority := high) digit4 : Nat.AtLeastTwo 4 := inferInstance
scoped instance (priority := high) digit6 : Nat.AtLeastTwo 6 := inferInstance
scoped instance (priority := high) digit10 : Nat.AtLeastTwo 10 := inferInstance
scoped instance (priority := high) mod5 : @NeZero ℕ Zero.ofOfNat0 5 := inferInstance

end Butson.DisplayNumerals

open scoped Butson.DisplayNumerals

section

noncomputable section

namespace Butson.OrderedFive.Display

/-- Residue indexing a row or column within a block of five. -/
abbrev Key := ZMod 5
/-- Block bit and residue labeling the ten positions along one axis. -/
abbrev Slot := Bool × Key

/-- Evaluate an ordered list at a residue modulo five. -/
@[expose] def five {X : Type} (x₀ x₁ x₂ x₃ x₄ : X) (j : Key) : X :=
  if j = 0 then x₀ else if j = 1 then x₁ else if j = 2 then x₂
  else if j = 3 then x₃ else x₄

/-- Fifth-root exponents for the first five rows and first five columns. -/
@[expose] def nw : Key → Key → Key :=
  five (five 0 0 0 0 0) (five 0 1 2 3 4) (five 0 2 4 1 3)
    (five 0 3 1 4 2) (five 0 4 3 2 1)

/-- Fifth-root exponents for the first five rows and last five columns. -/
@[expose] def ne : Key → Key → Key :=
  five (five 0 0 0 0 0) (five 4 0 1 2 3) (five 1 3 0 2 4)
    (five 1 4 2 0 3) (five 4 3 2 1 0)

/-- Fifth-root exponents for the last five rows and first five columns. -/
@[expose] def sw : Key → Key → Key :=
  five (five 0 3 2 2 3) (five 0 2 0 4 4) (five 0 1 3 1 0)
    (five 0 0 1 3 1) (five 0 4 4 0 2)

/-- Fifth-root exponents for the last five rows and last five columns. -/
@[expose] def se : Key → Key → Key :=
  five (five 0 1 4 4 1) (five 3 2 3 1 1) (five 2 4 3 4 2)
    (five 2 2 4 3 4) (five 3 1 1 3 2)

/-- Select the block and its exponent using the two indices. -/
@[expose] def digit (x y : Slot) : Key :=
  if x.1 then (if y.1 then se else sw) x.2 y.2
  else (if y.1 then ne else nw) x.2 y.2

/-- Exponent array of the displayed order-ten seed. -/
@[expose] def table : Matrix Slot Slot Key := Matrix.of digit

/-- Order-ten matrix obtained by taking positive fifth-root powers of the exponent array. -/
@[expose] def board : Matrix Slot Slot ℂ :=
  Matrix.of fun i j =>
    (Complex.exp (2 * (Real.pi : ℂ) * Complex.I / ((5 : ℕ) : ℂ))) ^ (table i j).val

end Butson.OrderedFive.Display
end
end

section

noncomputable section
namespace BHPrintedPair.P8

/-- The complex exponential at the positive angle `2π / q`. -/
@[expose] def positive (q : ℕ) : ℂ := Complex.exp (2 * (Real.pi : ℂ) * Complex.I / (q : ℂ))

/-- The real-valued order of the bare six-letter power. -/
@[expose] def N (r : ℕ) : ℝ := 6^r

open scoped BigOperators ComplexConjugate

variable {I K : Type} [Fintype I] [Field K]

/-- Ordered tangent equations for distinct rows, over the specified scalar field. -/
@[expose] def rows (σ : K →+* ℂ) (H : Matrix I I ℂ) : Set (Matrix I I K) :=
  {X | ∀ i k, i ≠ k →
    (∑ j : I, H i j * conj (H k j) * (σ (X i j) - σ (X k j))) = 0}

/-- Row-equation solutions vanishing along the distinguished row and column. -/
@[expose] def atFirst (σ : K →+* ℂ) (H : Matrix I I ℂ) (o : I) : Set (Matrix I I K) :=
  {X | X ∈ rows σ H ∧ (∀ i, X i o = 0) ∧ ∀ j, X o j = 0}

/-- Dimension over the coefficient field of the span of all row-equation solutions. -/
@[expose] def fullRank (σ : K →+* ℂ) (H : Matrix I I ℂ) : ℕ :=
  Module.finrank K ↥(Submodule.span K (rows σ H))

end BHPrintedPair.P8
end
end

section

noncomputable section
namespace Butson.SheetMeasure.CurveRows
open scoped ComplexConjugate

variable {I : Type} (H : Matrix I I ℂ)

/-- Positive root orders attainable after independent row and column phases. -/
@[expose] def attainable : Set ℕ := {k | 0 < k ∧ ∃ r c : I → ℂ,
    (∀ i, r i * conj (r i) = 1) ∧ (∀ j, c j * conj (c j) = 1) ∧
    ∀ i j, (r i * H i j * c j)^k = 1}

/-- Subspace with the chosen row and column fixed at zero velocity. -/
@[expose] def anchored {ι : Type*} (K : Type*) [Field K] (a : ι) : Submodule K (Matrix ι ι K) :=
  Submodule.span K {M | (∀ i, M i a = 0) ∧ ∀ j, M a j = 0}

variable {K : Type} [Fintype I] [Field K]

/-- Span of solutions to the ordered linearized row equations over the embedded field. -/
@[expose] def rows (σ : K →+* ℂ) (H : Matrix I I ℂ) : Submodule K (Matrix I I K) :=
  Submodule.span K {X | ∀ i k, i ≠ k →
    (∑ j : I, H i j * conj (H k j) * (σ (X i j) - σ (X k j))) = 0}

/-- Dimensions after fixing the marked axes, real first and rational second. -/
@[expose] noncomputable def defects (H : Matrix I I ℂ) (a : I) : ℕ × ℕ :=
  (Module.finrank ℝ ↥(rows Complex.ofRealHom H ⊓ anchored ℝ a),
   Module.finrank ℚ ↥(rows (Rat.castHom ℂ) H ⊓ anchored ℚ a))

end Butson.SheetMeasure.CurveRows
end
end

section

noncomputable section

namespace BHP6.Dita
open Complex
open scoped BigOperators ComplexConjugate Classical

/-- Six positions of the displayed Diţă matrix, starting with the dephasing origin. -/
inductive Site
  | o | up | s | um | vp | vm
  deriving DecidableEq

open Site

/-- The six positions over which each row equation is summed. -/
@[expose] def positions : Finset Site := {o, up, s, um, vp, vm}

/-- Complex square matrices indexed by the six positions of the family. -/
abbrev Mat := Matrix Site Site ℂ

/-- Assign six values in the row and column order of the displayed matrix. -/
@[expose] def six {α : Type} (a b c d e f : α) : Site → α
  | o => a
  | up => b
  | s => c
  | um => d
  | vp => e
  | vm => f

/-- The matrix `D₆(c)` in the parametrization of Proposition 6. -/
@[expose] def board (c : ℂ) : Mat := Matrix.of <| six
  (six 1 1 1 1 1 1)
  (six 1 (-1) I (-I) (-I*c) (I*c))
  (six 1 I (-1) I (-I) (-I))
  (six 1 (-I) I (-1) (I*c) (-I*c))
  (six 1 (-I*conj c) (-I) (I*conj c) (-1) I)
  (six 1 (I*conj c) (-I) (-I*conj c) I (-1))

variable {K : Type} [Field K]

/-- Solutions of the phase equations vanishing on both origin axes. -/
@[expose] def velocities (σ : K →+* ℂ) (c : ℂ) : Set (Matrix Site Site K) :=
  { X | (∀ i t : Site, i ≠ t →
      (∑ j ∈ positions, board c i j * conj (board c t j) * (σ (X i j) - σ (X t j))) = 0) ∧
    (∀ j : Site, X o j = 0) ∧ (∀ i : Site, X i o = 0) }

/-- Dephased dimension over the coefficient field embedded by `σ`. -/
@[expose] def defect (σ : K →+* ℂ) (c : ℂ) : ℕ :=
  Module.finrank K ↥(Submodule.span K (velocities σ c))

/-- Proposition 6 gives real defect four on the circle and rational defects at torsion phases. -/
@[expose] def statement : Prop :=
  ∀ c : ℂ, ‖c‖ = 1 →
    defect ofRealHom c = 4 ∧
    ((∃ n : ℕ, 0 < n ∧ c^n = 1) →
      defect (Rat.castHom ℂ) c = if c^4 = 1 then 4 else 1)

end BHP6.Dita
end
end

section

noncomputable section

namespace BHT4Printed
open Butson.OrderedFive.Display (Slot Key table)

/-- Row and column labels for a single entry of the order-ten matrix. -/
abbrev Site := Slot × Slot
/-- Complex matrices acting on the 100 phase coordinates. -/
abbrev Space := Matrix Site Site ℂ
/-- Unitary group of the phase-coordinate space. -/
abbrev Full := ↥(Matrix.unitaryGroup Site ℂ)

/-- Four-term alternating exponent of the rectangle determined by two entries. -/
@[expose] def rect (a b : Site) : Key :=
  table a.1 b.2 - table b.1 b.2 + table b.1 a.2 - table a.1 a.2

/-- Twisted Berezin matrix normalized by the seed order ten. -/
@[expose] def B (u : Keyˣ) : Space :=
  Matrix.of fun a b => (10 : ℂ)⁻¹ *
    (Complex.exp (2 * (Real.pi : ℂ) * Complex.I / ((5 : ℕ) : ℂ))) ^
      ((u : Key) * rect a b).val

/-- Unitaries representing the untwisted Berezin matrix. -/
@[expose] def cyclicLetters : Set Full := {x | x.val = B 1}

/-- Unitaries representing the four nonzero twists modulo five. -/
@[expose] def jointLetters : Set Full := {x | ∃ u : Keyˣ, x.val = B u}

/-- Closed subgroup generated by the untwisted matrix. -/
@[expose] def C : Subgroup Full :=
  (Subgroup.closure cyclicLetters).topologicalClosure

/-- Closed subgroup generated by all the Galois twists. -/
@[expose] def G : Subgroup Full :=
  (Subgroup.closure jointLetters).topologicalClosure

open scoped Matrix.Norms.Operator

/-- Every point of the exponential line lies in the specified subgroup image. -/
@[expose] def direction (H : Subgroup Full) (V : Space) : Prop :=
  ∀ t : ℝ, NormedSpace.exp (t • V) ∈ (fun x : Full => x.val) '' (H : Set Full)

/-- Real dimension spanned by generators of one-parameter subgroups. -/
@[expose] def dimension (H : Subgroup Full) : ℕ :=
  Module.finrank ℝ ↥(Submodule.span ℝ {V : Space | direction H V})

end BHT4Printed
end
end

section

/- Numerical clauses of the prime inversion theorem.
   The two comparisons with other named examples are separate. -/
noncomputable section
namespace BHT10Inversion
open scoped ComplexConjugate

/-- One of two blocks together with a residue indexing a site inside it. -/
abbrev Axis (p : ℕ) := Bool × ZMod p

/-- Standard positive primitive root of order `p`. -/
noncomputable abbrev root (p : ℕ) : ℂ := BHPrintedPair.P8.positive p

/-- Fourier character evaluated at the indicated residue. -/
@[expose] def tone {p : ℕ} (x : ZMod p) : ℂ := root p ^ x.val

/-- Two Fourier blocks above and inverse-column Fourier blocks below, with lower right negated. -/
@[expose] def seed (p : ℕ) : Matrix (Axis p) (Axis p) ℂ := Matrix.of fun i c =>
  if i.1 then
    if c.1 then -tone (i.2 * c.2⁻¹) else tone (i.2 * c.2⁻¹)
  else tone (i.2 * c.2)

-- The range starts at zero; its first term for positive m is gcd(0,m) = m.
/-- Sum of the gcds with `m` over one full set of residues, including zero. -/
@[expose] def gamma (m : ℕ) : ℕ := ∑ i ∈ Finset.range m, Nat.gcd i m

variable {I K : Type} [Fintype I] [Field K]

/-- Full row-orthogonality equations with velocities embedded by the chosen field map. -/
@[expose] def equations (σ : K →+* ℂ) (H : Matrix I I ℂ) : Set (Matrix I I K) :=
  BHPrintedPair.P8.rows σ H

/-- Dimension over the coefficient field of the span of the full tangent solutions. -/
@[expose] def full (σ : K →+* ℂ) (H : Matrix I I ℂ) : ℕ :=
  Module.finrank K ↥(Submodule.span K (equations σ H))

/-- Dimension of the tangent span with the marked row and column set to zero. -/
@[expose] def marked (σ : K →+* ℂ) (H : Matrix I I ℂ) (a : I) : ℕ :=
  Module.finrank K ↥(Submodule.span K {X : Matrix I I K |
    X ∈ equations σ H ∧ (∀ i, X i a = 0) ∧ ∀ j, X a j = 0})

/-- Theorem 10 gives the prime inversion defect counts and the lower gap bound `2p−5`. -/
@[expose] def numerical : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], 5 ≤ p →
    let H := seed p
    Fintype.card (Axis p) = 2*p ∧
    (∀ i c, H i c * conj (H i c) = 1) ∧
    (∀ i c, (H i c)^(2*p) = 1) ∧
    (∀ i k, (∑ c, H i c * conj (H k c)) =
      if i = k then ((2*p : ℕ) : ℂ) else 0) ∧
    full Complex.ofRealHom H = (9*p-3)/2 + gamma (p-1) ∧
    full (Rat.castHom ℂ) H = 5*p-1 ∧
    full (Rat.castHom ℂ) H + (2*p-5) ≤ full Complex.ofRealHom H ∧
    (p = 5 → (marked Complex.ofRealHom H (false,0),
      marked (Rat.castHom ℂ) H (false,0)) = (10,5))

end BHT10Inversion
end
end

section

noncomputable section

namespace BHP3Printed
open Butson.OrderedFive.Display (Slot board)
open Butson.SheetMeasure
open scoped BigOperators ComplexConjugate

/-- The displayed order-ten fifth-root seed tensored with itself. -/
@[expose] def square : Matrix (Slot × Slot) (Slot × Slot) ℂ :=
  Matrix.of fun i j => board i.1 j.1 * board i.2 j.2

variable {I : Type} [Fintype I] [DecidableEq I]

/-- Entries are unimodular `k`th roots with row Gram equal to the order times the identity. -/
@[expose] def BH (H : Matrix I I ℂ) (k : ℕ) : Prop :=
  (∀ i j, H i j * conj (H i j) = 1) ∧
  (∀ i l, (∑ j : I, H i j * conj (H l j)) =
    if i = l then (Fintype.card I : ℂ) else 0) ∧
  ∀ i j, H i j ^ k = 1

/-- Positive root orders attainable by independent unit phases on the two axes. -/
@[expose] def levels (H : Matrix I I ℂ) : Set ℕ :=
  {k | 0 < k ∧ ∃ r c : I → ℂ,
    (∀ i, r i * conj (r i) = 1) ∧ (∀ j, c j * conj (c j) = 1) ∧
    BH (Matrix.of fun i j => r i * H i j * c j) k}

/-- Proposition 3 gives exact level five and dephased pairs `(0,0)` and `(419,259)`. -/
@[expose] def statement : Prop :=
  CurveRows.defects board (false,0) = (0,0) ∧
  CurveRows.defects square ((false,0),(false,0)) = (419,259) ∧
  IsLeast (levels board) 5 ∧ IsLeast (levels square) 5 ∧
  Fintype.card (Slot × Slot) = 100

end BHP3Printed
end
end

section

noncomputable section

namespace BHT4Printed
open Butson.OrderedFive.Display (Slot board)
open Butson.SheetMeasure
open Filter Asymptotics
open scoped BigOperators ComplexConjugate

/-- Index set for an ordinary power of the order-ten seed. -/
abbrev Word (r : ℕ) := Fin r → Slot

/-- Ordinary power of the displayed fifth-root matrix, with no conjugated factors. -/
@[expose] def power (r : ℕ) : Matrix (Word r) (Word r) ℂ :=
  Matrix.of fun x y => ∏ t : Fin r, board (x t) (y t)

/-- Constant word at the first row and column of the seed. -/
@[expose] def first (r : ℕ) : Word r := fun _ => (false, 0)

/-- Real defect with both axes fixed at the chosen word. -/
@[expose] def realAt (α : ∀ r : ℕ, Word r) (r : ℕ) : ℝ := (CurveRows.defects (power r) (α r)).1

/-- Rational defect with both axes fixed at the chosen word. -/
@[expose] def rationalAt (α : ∀ r : ℕ, Word r) (r : ℕ) : ℝ := (CurveRows.defects (power r) (α r)).2

/-- Hadamard and exact level-five conditions for a specified tensor height. -/
@[expose] def levelFive (r : ℕ) : Prop :=
  let H := power r
  (∀ i j, H i j * conj (H i j) = 1) ∧
  (∀ i k, (∑ t : Word r, H i t * conj (H k t)) =
    if i = k then (Fintype.card (Word r) : ℂ) else 0) ∧
  (∀ i j, H i j ^ 5 = 1) ∧ IsLeast (CurveRows.attainable H) 5

/-- Dimension bounds, defect equivalents and gap estimates at the chosen anchors. -/
@[expose] def statementAt (α : ∀ r : ℕ, Word r) : Prop :=
  let c := dimension C
  let g := dimension G
  (1 ≤ c ∧ c ≤ 6 ∧ 2 ≤ g - c) ∧
  (∃ A B : ℝ, 0 < A ∧ 0 < B ∧
    IsEquivalent atTop (realAt α)
      (fun r : ℕ => A * ((10 : ℝ)^r)^2 * (r : ℝ)^(-((c : ℝ)/2))) ∧
    IsEquivalent atTop (rationalAt α)
      (fun r : ℕ => B * ((10 : ℝ)^r)^2 * (r : ℝ)^(-((g : ℝ)/2)))) ∧
  IsBigO atTop (fun r => rationalAt α r / realAt α r)
    (fun r : ℕ => 1 / Real.log ((10 : ℝ)^r)) ∧
  (∃ K : ℝ, 0 < K ∧ ∀ᶠ r : ℕ in atTop,
    K * (((10 : ℝ)^r)^2 / Real.log ((10 : ℝ)^r)^3) ≤ realAt α r - rationalAt α r) ∧
  ∀ r : ℕ, 0 < r → Fintype.card (Word r) = 10^r ∧ levelFive r

/-- Theorem 4 gives the defect rates and exact level five with the first word fixed. -/
@[expose] def statement : Prop := statementAt first

end BHT4Printed
end
end

section

noncomputable section
namespace BHT10Inversion.Examples
open Butson.OrderedFive.Display (board)

/-- The signed four chirps in outer-bit then inner-key order, with the
    common phase removed. No rank or equivalence test defines this input. -/
@[expose] def reference : Matrix (Axis 5) (Axis 5) ℂ :=
  Matrix.of fun i j =>
    let x := (j.2 - i.2)^2
    if i.1 then
      if j.1 then -tone (4*x) else -tone (2*x)
    else
      if j.1 then -tone (3*x) else tone (1*x)

/-- Dephased real and rational dimensions at the first site of the first block. -/
@[expose] def atOrigin (H : Matrix (Axis 5) (Axis 5) ℂ) : ℕ × ℕ :=
  (marked Complex.ofRealHom H (false,0), marked (Rat.castHom ℂ) H (false,0))

/-- The order-ten inversion defect pair differs from the signed chirp and fifth-root pairs. -/
@[expose] def separated : Prop :=
  atOrigin (seed 5) ≠ atOrigin reference ∧ atOrigin (seed 5) ≠ atOrigin board

end BHT10Inversion.Examples
end
end

section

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
end
end

section

namespace BHT10Inversion.Examples

/-- The inversion formula and the two labelled order-ten comparisons. -/
@[expose] def claim : Prop := numerical ∧ separated

end BHT10Inversion.Examples
end

namespace ButsonDefectSeeds

/-- Physical seed and its tensor square: ordered dephased pairs, Gram-inclusive least levels
five, and order 100 of the square. -/
theorem isolatedSeedSquare : BHP3Printed.statement :=
  by sorry

/-- Both dephased seed tower asymptotic equivalents, dimension bounds, rational share and gap
estimates, and exact level five at positive heights. -/
theorem fifthTensorTower : BHT4Printed.statement :=
  by sorry

/-- Fourier inflation at a positive multiple of five, physical least level and fixed-q share
with the common coefficient divided by a positive divisor of q. -/
theorem fourierInflation : BHC5Printed.statement :=
  by sorry

/-- Physical Diţă family: real dephased defect four on the unit circle, with the two specified
torsion cases for the rational defect. -/
theorem ditaDefects : BHP6.Dita.statement :=
  by sorry

/-- Prime-inversion family for p at least five: physical Butson data, dimensions, lower gap
and both distinctions at p=5. -/
theorem defectInversion : BHT10Inversion.Examples.claim :=
  by sorry

end ButsonDefectSeeds
