module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.Index
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Mathlib.LinearAlgebra.Matrix.Defs
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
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
scoped instance (priority := high) digit25 : Nat.AtLeastTwo 25 := inferInstance
scoped instance (priority := high) digit663552 : Nat.AtLeastTwo 663552 := inferInstance
scoped instance (priority := high) digit6635520 : Nat.AtLeastTwo 6635520 := inferInstance
scoped instance (priority := high) mod5 : @NeZero ℕ Zero.ofOfNat0 5 := inferInstance
scoped instance (priority := high) mod6 : @NeZero ℕ Zero.ofOfNat0 6 := inferInstance
attribute [local instance high] instPowNat
scoped instance (priority := high) pow2 (r : ℕ) : @NeZero ℕ Zero.ofOfNat0 (2 ^ r) := inferInstance

end Butson.DisplayNumerals

open scoped Butson.DisplayNumerals

/-! The fixed-level relative defect. The order is arbitrary and positive. -/
section

namespace Butson.FixedLevelStatement
variable {I F : Type} [Fintype I] [Field F]

/-- Ordered phase tangents with entries in the specified coefficient field. -/
@[expose] def tangent (f : F →+* ℂ) (H : Matrix I I ℂ) : Set (I × I → F) :=
  {X | ∀ i l : I, i ≠ l →
    (∑ j, (H i j * star (H l j)) * (f (X (i, j)) - f (X (l, j)))) = 0}

/-- Both strips through the same chosen origin are zero. -/
@[expose] def pinned (f : F →+* ℂ) (H : Matrix I I ℂ) (o : I) : Set (I × I → F) :=
  {X | X ∈ tangent f H ∧ (∀ i, X (i, o) = 0) ∧ (∀ j, X (o, j) = 0)}

/-- Both dimensions are taken over the coefficient field of the array. -/
@[expose] noncomputable def defect (f : F →+* ℂ) (H : Matrix I I ℂ) : ℝ :=
  (Module.finrank F (Submodule.span F (tangent f H)) : ℝ)

/-- Dephased defect on the original labels. -/
@[expose] noncomputable def primed (f : F →+* ℂ) (H : Matrix I I ℂ) (o : I) : ℝ :=
  (Module.finrank F (Submodule.span F (pinned f H o)) : ℝ)

end Butson.FixedLevelStatement
end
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

/- Literal order and positive twelfth root of the numbered array. -/
noncomputable section
namespace BHP9.Printed
/-- A row or column index of the displayed six-by-six twelfth-root matrix. -/
abbrev Site := Fin 6

/-- One row of six exponents addressed by its column index. -/
@[expose] def line {T : Type} (a b c d e f : T) (j : Site) : T :=
  if j.val = 0 then a else if j.val = 1 then b else if j.val = 2 then c
  else if j.val = 3 then d else if j.val = 4 then e else f

/-- Twelfth-root exponents of the displayed dephased matrix. -/
@[expose] def digit (i : Site) : Site → ℕ :=
  line
    (line 0 0 0 0 0 0)
    (line 0 0 3 6 6 9)
    (line 0 3 9 4 10 6)
    (line 0 6 7 1 4 10)
    (line 0 6 1 10 7 4)
    (line 0 9 6 7 1 3)
    i

/-- Primitive twelfth root with argument `π/6`. -/
@[expose] def root : ℂ := (((Real.sqrt 3 : ℝ) : ℂ) + Complex.I) / 2

/-- Displayed order-six matrix formed by exponentiating the dephased table. -/
@[expose] def H : Matrix Site Site ℂ := Matrix.of fun i j => root ^ digit i j
end BHP9.Printed
end
end
section

/- The entries specify each matrix letter. The definitions take no
   separate lift, action, measure or local chart as input. -/
noncomputable section
namespace BHT1TensorStatement
open Filter
open scoped Topology ComplexConjugate

/-- Unitary group on the space of phase coordinates. -/
abbrev Ambient (I : Type) [Fintype I] [DecidableEq I] :=
  ↥(Matrix.unitaryGroup (I × I) ℂ)

variable {I : Type} [Fintype I] [DecidableEq I]

/-- Berezin matrix of the entrywise power indexed by a unit modulo `k`. -/
@[expose] def direction {k : ℕ} (H : Matrix I I ℂ) (u : (ZMod k)ˣ) : Matrix (I × I) (I × I) ℂ :=
  let A : Matrix I I ℂ := Matrix.of fun i j => H i j ^ (u : ZMod k).val
  Matrix.of fun p q => (Fintype.card I : ℂ)⁻¹ *
    (A p.1 q.2 * conj (A q.1 q.2) * A q.1 p.2 * conj (A p.1 p.2))

/-- Unitary matrices arising from all the Galois twists. -/
@[expose] def generators (k : ℕ) (H : Matrix I I ℂ) : Set (Ambient I) :=
  {x | ∃ u : (ZMod k)ˣ, x.val = direction H u}

/-- Topological closure of the group generated by the twisted operators. -/
@[expose] def joint (k : ℕ) (H : Matrix I I ℂ) : Subgroup (Ambient I) :=
  (Subgroup.closure (generators k H)).topologicalClosure

/-- Elements of the specified subgroup representing the untwisted operator. -/
@[expose] def firstSet (k : ℕ) (H : Matrix I I ℂ) (G : Subgroup (Ambient I)) : Set G :=
  {x | x.val.val = direction H (1 : (ZMod k)ˣ)}

/-- Closed subgroup generated by the untwisted operator inside the given group. -/
@[expose] def cyclic (k : ℕ) (H : Matrix I I ℂ) (G : Subgroup (Ambient I)) : Subgroup G :=
  (Subgroup.closure (firstSet k H G)).topologicalClosure
section Dimension
open scoped Matrix.Norms.Operator

/-- Velocities of curves through the identity locally lying in the matrix set. -/
@[expose] def velocities (S : Set (Matrix I I ℂ)) : Set (Matrix I I ℂ) :=
  {X | ∃ γ : ℝ → Matrix I I ℂ, γ 0 = 1 ∧
    (∀ᶠ t in 𝓝 (0 : ℝ), γ t ∈ S) ∧ HasDerivAt γ X 0}

/-- Real dimension spanned by the admissible velocities at the identity. -/
@[expose] def dimension (S : Set (Matrix I I ℂ)) : ℕ :=
  Module.finrank ℝ (Submodule.span ℝ (velocities S))
end Dimension

/-- Tensor product of the seed with its entrywise conjugate. -/
@[expose] def pair (H : Matrix I I ℂ) : Matrix (I × I) (I × I) ℂ :=
  Matrix.of fun x y => H x.1 y.1 * conj (H x.2 y.2)

/-- Ordinary tensor power in the order of the word positions. -/
@[expose] def power (H : Matrix I I ℂ) (r : ℕ) : Matrix (Fin r → I) (Fin r → I) ℂ :=
  Matrix.of fun i j => ∏ t : Fin r, H (i t) (j t)

variable {K : Type} [Field K]

/-- Linearized orthogonality equations for every ordered pair of distinct rows. -/
@[expose] def ordered (σ : K →+* ℂ) (H : Matrix I I ℂ) (X : Matrix I I K) : Prop :=
  ∀ i k, i ≠ k → (∑ j : I, H i j * conj (H k j) * (σ (X i j) - σ (X k j))) = 0

/-- Full phase dimension over the embedded field at tensor height `r`. -/
@[expose] def full (σ : K →+* ℂ) (H : Matrix I I ℂ) (r : ℕ) : ℝ :=
  (Module.finrank K ↥(Submodule.span K {X | ordered σ (power H r) X}) : ℝ)

/-- Tensor phase dimension after fixing both axes through the chosen word. -/
@[expose] def primed (σ : K →+* ℂ) (H : Matrix I I ℂ) (a : ∀ r : ℕ, Fin r → I) (r : ℕ) : ℝ :=
  (Module.finrank K ↥(Submodule.span K {X | ordered σ (power H r) X ∧
    (∀ i, X i (a r) = 0) ∧ ∀ j, X (a r) j = 0}) : ℝ)

variable {G : Type*} [Group G]

/-- Power-law limit after rescaling by `r^a`, with coefficient `A`. -/
@[expose] def Law (a : ℝ) (F : ℕ → ℝ) (A : ℝ) : Prop :=
  Tendsto (fun r : ℕ => (r : ℝ)^a * F r) atTop (𝓝 A)

/-- Half the joint dimension minus half the cyclic dimension. -/
@[expose] noncomputable def delta (c g : ℕ) := ((g : ℝ) - (c : ℝ)) / 2

/-- Matching full and dephased leading terms with eventually positive denominators. -/
@[expose] def Sharp (H : Matrix I I ℂ) (a : ∀ r : ℕ, Fin r → I) (c g : ℕ) (b : ℝ) : Prop :=
  let X := full Complex.ofRealHom H
  let Y := full (Rat.castHom ℂ) H
  let X' := primed Complex.ofRealHom H a
  let Y' := primed (Rat.castHom ℂ) H a
  (∀ᶠ r in atTop, 0 < X r ∧ 0 < X' r) ∧
    Law (delta c g) (fun r => Y r / X r) b ∧ Law (delta c g) (fun r => Y' r / X' r) b

/-- Both inverse-index limits and both criteria for equality at every positive height. -/
@[expose] def Indexed (C : Subgroup G) (H : Matrix I I ℂ) (a : ∀ r : ℕ, Fin r → I) : Prop :=
  let X := full Complex.ofRealHom H
  let Y := full (Rat.castHom ℂ) H
  let X' := primed Complex.ofRealHom H a
  let Y' := primed (Rat.castHom ℂ) H a
  (∀ r, 0 < X r) ∧ (∀ᶠ r in atTop, 0 < X' r) ∧
  Tendsto (fun r => Y r / X r) atTop (𝓝 ((C.index : ℝ)⁻¹)) ∧
  Tendsto (fun r => Y' r / X' r) atTop (𝓝 ((C.index : ℝ)⁻¹)) ∧
  ((∀ r : ℕ, 0 < r → X r = Y r) ↔ C = ⊤) ∧
  ((∀ r : ℕ, 0 < r → X' r = Y' r) ↔ C = ⊤)

/-- Index laws at every anchor and a common sharp rate when the joint dimension is larger. -/
@[expose] def Conclusions (C : Subgroup G) (H : Matrix I I ℂ) (c g : ℕ) : Prop :=
  (∀ a : (∀ r : ℕ, Fin r → I), Indexed C H a) ∧
  (c < g → ∃ b : ℝ, 0 < b ∧ ∀ a : (∀ r : ℕ, Fin r → I), Sharp H a c g b)

/-- Paired conclusions, and ordinary ones when the determinant image is finite. -/
@[expose] def read (H : Matrix I I ℂ) (G₀ : Subgroup (Ambient I)) (C : Subgroup G₀) : Prop :=
  let A := fun x : G₀ => x.val.val
  let c := dimension (Set.range fun x : C => A x.val)
  let g := dimension (Set.range A)
  Conclusions C (pair H) c g ∧
    ((Set.range fun x => (A x).det).Finite → Conclusions C H c g)

/-- Evaluate the tensor law at the closed cyclic subgroup of the given group. -/
@[expose] def atGroup (k : ℕ) (H : Matrix I I ℂ) (G₀ : Subgroup (Ambient I)) : Prop :=
  read H G₀ (cyclic k H G₀)

/-- Theorem 1 relates both tensor defect ratios to the group index for orders at least two. -/
@[expose] def claim : Prop :=
  ∀ (J : Type) [Fintype J] [DecidableEq J] (k : ℕ) (H : Matrix J J ℂ),
    0 < k → 2 ≤ Fintype.card J → (∀ i j, H i j ^ k = 1) →
    H * H.conjTranspose = (Fintype.card J : ℂ) • (1 : Matrix J J ℂ) →
    atGroup k H (joint k H)
end BHT1TensorStatement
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

namespace BHPrintedPair.P12
/-- The positive-argument fifth root used in the literal block family. -/
@[expose] noncomputable def root : ℂ :=
  Complex.exp (2 * (Real.pi : ℂ) * Complex.I / ((5 : ℕ) : ℂ))
end BHPrintedPair.P12

namespace BHP3Rect.Numbered
/-- The same fifth root for the ordered square seed. -/
@[expose] noncomputable def fifthRoot : ℂ :=
  BHPrintedPair.P12.root
end BHP3Rect.Numbered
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

/-! The shared ordered six-by-six exponent display for Propositions 7 and 8. -/
section

namespace BHP7Quadratic
/-- Six exponents modulo eight in the column order of equation (1). -/
@[expose] def line (a b c d e f : ZMod 8) (j : Fin 6) : ZMod 8 :=
  match j.val with
  | 0 => a
  | 1 => b
  | 2 => c
  | 3 => d
  | 4 => e
  | _ => f
end BHP7Quadratic

namespace BHPrintedPair.P8
/-- An exponent row of the order-six seed, indexed from zero. -/
@[expose] def digitRow (a b c d e f : ZMod 8) (j : Fin 6) : ZMod 8 :=
  BHP7Quadratic.line a b c d e f j

/-- The six exponent rows of equation (1) in their displayed order. -/
@[expose] def table : Fin 6 → Fin 6 → ZMod 8 := fun i =>
  match i.val with
  | 0 => digitRow 0 0 0 0 0 0
  | 1 => digitRow 0 0 2 4 4 6
  | 2 => digitRow 0 2 6 1 5 4
  | 3 => digitRow 0 4 3 7 1 5
  | 4 => digitRow 0 4 7 5 3 1
  | _ => digitRow 0 6 4 3 7 2
end BHPrintedPair.P8

namespace Butson.EightGap.Spin.Digits.Six
/-- Exponents of the eighth-root seed for the exact pivot calculation. -/
@[expose] def table : Fin 6 → Fin 6 → ZMod 8 := BHPrintedPair.P8.table
end Butson.EightGap.Spin.Digits.Six

namespace BHP7Quadratic
/-- Exponents of the eighth-root seed for the quadratic defect gap. -/
@[expose] def table : Fin 6 → Fin 6 → ZMod 8 := Butson.EightGap.Spin.Digits.Six.table
end BHP7Quadratic

namespace BHP8Eighth
/-- Exponents of the eighth-root seed in the ordinary tensor calculation. -/
@[expose] def table : Fin 6 → Fin 6 → ZMod 8 := BHP7Quadratic.table
end BHP8Eighth
end

/-! Ordinary tensor powers of a square matrix, used below for the order-25 profiles. -/
section

namespace Butson.FifthInflation
variable {I : Type}

/-- Ordinary powers. There is no conjugation on alternate sites. -/
@[expose] noncomputable def ordinary (A : Matrix I I ℂ) (r : ℕ) :
    Matrix (Fin r → I) (Fin r → I) ℂ :=
  fun a b => ∏ s : Fin r, A (a s) (b s)

end Butson.FifthInflation
end
section

/- The level-twelve seed in Proposition 9 uses ordered ordinary powers. -/
noncomputable section
namespace BHP9.Printed
open Filter
open scoped Real Topology
open BHT1TensorStatement (full primed)

/-- Order of the ordinary tensor power of the six-row seed. -/
@[expose] def N (r : ℕ) : ℕ := 6^r

export BHPrintedPair.P8 (positive)

/-- Twelfth-root seed tensored with the order-`q` Fourier matrix. -/
@[expose] def K (q : ℕ) : Matrix (Site × ZMod q) (Site × ZMod q) ℂ :=
  Matrix.of fun i j => H i.1 j.1 * positive q ^ (i.2 * j.2).val

/-- The full and dephased rational shares are eventually at most a constant times `r⁻⁷`. -/
@[expose] def decay {I : Type} [Fintype I]
    (A : Matrix I I ℂ) (a : ∀ r : ℕ, Fin r → I) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ r : ℕ in atTop,
    0 < r ∧ 0 < full Complex.ofRealHom A r ∧ 0 < primed Complex.ofRealHom A a r ∧
    full (Rat.castHom ℂ) A r / full Complex.ofRealHom A r ≤ C / (r : ℝ)^7 ∧
    primed (Rat.castHom ℂ) A a r / primed Complex.ofRealHom A a r ≤ C / (r : ℝ)^7

end BHP9.Printed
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
namespace BHP7Quadratic
open scoped ComplexConjugate

/-- Physical row or column label in a tensor product of orders `m` and six. -/
abbrev Axis (m : ℕ) := Fin m × Fin 6
/-- Six-by-six array of exponents modulo eight. -/
abbrev Table := Fin 6 → Fin 6 → ZMod 8

/-- Primitive eighth root with argument `π/4`. -/
@[expose] def literalRoot : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I / (8 : ℕ))

/-- The order-six matrix of equation (1) obtained from its exponents. -/
@[expose] def six : Matrix (Fin 6) (Fin 6) ℂ :=
  Matrix.of fun i j => literalRoot ^ (table i j).val

variable {m : ℕ}

/-- Entries are signs and the row Gram is `mI`. -/
@[expose] def realHadamard (K : Matrix (Fin m) (Fin m) ℝ) : Prop :=
  (∀ i j, K i j = 1 ∨ K i j = -1) ∧
  ∀ i k, (∑ j, K i j * K k j) = if i = k then (m : ℝ) else 0

/-- Tensor a real matrix with the order-six eighth-root seed. -/
@[expose] def product (K : Matrix (Fin m) (Fin m) ℝ) : Matrix (Axis m) (Axis m) ℂ :=
  Matrix.of fun i j => (K i.1 j.1 : ℂ) * six i.2 j.2

/-- Positive root orders attainable by row and column phase changes. -/
@[expose] def attainable (A : Matrix (Axis m) (Axis m) ℂ) : Set ℕ :=
  {k | 0 < k ∧ ∃ r c : Axis m → ℂ,
    (∀ i, r i * conj (r i) = 1) ∧ (∀ j, c j * conj (c j) = 1) ∧
    ∀ i j, (r i * A i j * c j)^k = 1}

variable {F : Type} [Field F]

/-- Linearized row equations for phase velocities over the embedded field. -/
@[expose] def equations (σ : F →+* ℂ) (A : Matrix (Axis m) (Axis m) ℂ) :
    Set (Matrix (Axis m) (Axis m) F) :=
  {X | ∀ i k, i ≠ k →
    (∑ j, A i j * conj (A k j) * (σ (X i j) - σ (X k j))) = 0}

/-- Dimension of the full phase space of solutions before dephasing. -/
@[expose] def full (σ : F →+* ℂ) (A : Matrix (Axis m) (Axis m) ℂ) : ℕ :=
  Module.finrank F ↥(Submodule.span F (equations σ A))

/-- Dimension after requiring zero velocity on the two marked axes. -/
@[expose] def marked (σ : F →+* ℂ) (A : Matrix (Axis m) (Axis m) ℂ) (a : Axis m) : ℕ :=
  Module.finrank F ↥(Submodule.span F {X : Matrix (Axis m) (Axis m) F |
    X ∈ equations σ A ∧ (∀ i, X i a = 0) ∧ ∀ j, X a j = 0})

/-- Least level, dephased dimensions and the quadratic gap of the full defects. -/
@[expose] def conclusion (K : Matrix (Fin m) (Fin m) ℝ) (a : Axis m) : Prop :=
  let A := product K
  let N := Fintype.card (Axis m)
  IsLeast (attainable A) 8 ∧ N = 6*m ∧
  marked Complex.ofRealHom A a = 10*m^2 - 7*m + 1 ∧
  marked (Rat.castHom ℂ) A a = 7*m^2 - 7*m + 1 ∧
  N^2 = 12 * (full Complex.ofRealHom A - full (Rat.castHom ℂ) A)

/-- General real tensor factors and the existence of dyadic examples for the same formulas. -/
@[expose] def statement : Prop :=
  (∀ (m : ℕ) (hm : 0 < m) (K : Matrix (Fin m) (Fin m) ℝ),
    realHadamard K → conclusion K (⟨0,hm⟩,0)) ∧
  ∀ r : ℕ, ∃ K : Matrix (Fin (2^r)) (Fin (2^r)) ℝ,
    realHadamard K ∧ conclusion K (0,0)
end BHP7Quadratic
end
end
section

/-! The same ordered eighth-root array and single-clock powers for Proposition 8. -/
noncomputable section
namespace BHPrintedPair.P8
open Filter
open scoped Real Topology ComplexConjugate

/-- A word of six-valued indices for an ordinary tensor power. -/
abbrev Word (r : ℕ) := Fin r → Fin 6
/-- A tensor word with one extra Fourier coordinate. -/
abbrev WithClock (q r : ℕ) := Word r × ZMod q

/-- Eighth-root seed of equation (1) at the positive primitive root. -/
@[expose] def base : Matrix (Fin 6) (Fin 6) ℂ := Matrix.of fun i j => positive 8 ^ (table i j).val

/-- Ordinary tensor power of the order-six seed. -/
@[expose] def power (r : ℕ) : Matrix (Word r) (Word r) ℂ :=
  Matrix.of fun i j => ∏ n : Fin r, base (i n) (j n)

/-- Attach one order-`q` Fourier matrix to the entire tensor power. -/
@[expose] def attached (q r : ℕ) : Matrix (WithClock q r) (WithClock q r) ℂ :=
  Matrix.of fun x y => power r x.1 y.1 * positive q ^ (x.2*y.2).val
end BHPrintedPair.P8
end
end

/-! Ordinary powers of the block matrix at five, in the original positive phase convention. -/
section

namespace Butson.Quintic
open Filter
open scoped Topology
open Butson.FixedLevelStatement (defect primed)
open Butson.FifthInflation (ordinary)

/-- Residues modulo five indexing the two factors of the block construction. -/
abbrev F := Butson.OrderedFive.Display.Key
/-- A pair of residues labels one of the 25 rows or columns. -/
abbrev Index := F × F
/-- One permutation of the five inner coordinates for each outer row. -/
abbrev Profile := F → Equiv.Perm F

/-- Each outer row uses one permutation, which may move zero. -/
@[expose] noncomputable def matrix (P : Profile) : Matrix Index Index ℂ :=
  fun i j => ZMod.stdAddChar (i.1 * j.1 + i.2 * P i.1 j.2)

/-- The exceptional block is one, not zero. -/
@[expose] def J : Profile := fun s =>
  if s = 1 then Equiv.swap 0 1 else Equiv.refl F

/-- Output affine equivalence, before choosing any normalization. -/
@[expose] def affine (p q : Equiv.Perm F) : Prop :=
  ∃ a b : F, a ≠ 0 ∧ ∀ y, p y = a * q y + b

/-- Full real defect of the literal ordinary power. -/
@[expose] noncomputable def R (P : Profile) (r : ℕ) : ℝ :=
  defect (algebraMap ℝ ℂ) (ordinary (matrix P) r)

/-- Full rational defect of the same matrix. -/
@[expose] noncomputable def S (P : Profile) (r : ℕ) : ℝ :=
  defect (algebraMap ℚ ℂ) (ordinary (matrix P) r)

/-- Real defect after fixing the row and column indexed by the word `o`. -/
@[expose] noncomputable def R' (P : Profile) (r : ℕ) (o : Fin r → Index) : ℝ :=
  primed (algebraMap ℝ ℂ) (ordinary (matrix P) r) o

/-- Rational defect with the same word `o` fixed on both axes. -/
@[expose] noncomputable def S' (P : Profile) (r : ℕ) (o : Fin r → Index) : ℝ :=
  primed (algebraMap ℚ ℂ) (ordinary (matrix P) r) o

end Butson.Quintic
end
section
noncomputable section
namespace BHP9.Printed.ExactEdition
open Filter
open scoped Real Topology
open BHT1TensorStatement (full primed power)

/-- Proposition 9 gives defect estimates, share decay and exact levels after Fourier inflation. -/
@[expose] def claim : Prop :=
  Tendsto (fun r : ℕ => Real.sqrt (r : ℝ) * (full Complex.ofRealHom H r / (N r : ℝ)^2))
    atTop (𝓝 (Real.sqrt 3 / (4 * Real.sqrt π))) ∧
  (∃ b : ℝ, 0 < b ∧ ∀ᶠ r : ℕ in atTop,
    (r : ℝ)^7 * Real.sqrt (r : ℝ) * full (Rat.castHom ℂ) H r ≤ b * (N r : ℝ)^2) ∧
  decay H (fun _ _ => 0) ∧
  ∀ (q : ℕ) [NeZero q], 12 ∣ q →
    decay (K q) (fun _ _ => (0,0)) ∧
    ∀ r : ℕ, 0 < r → IsLeast (BHP3Printed.levels (power (K q) r)) q
end BHP9.Printed.ExactEdition
end
end
section
noncomputable section
namespace BHP7Printed
open BHP7Quadratic (Axis product realHadamard marked)

/-- Precise marked defect formulas and a specified least level for the product. -/
@[expose] def atMark (k : ℕ) {m : ℕ} (K : Matrix (Fin m) (Fin m) ℝ) (a : Axis m) : Prop :=
  let A := product K
  let N := Fintype.card (Axis m)
  IsLeast (BHP3Printed.levels A) k ∧ N = 6*m ∧
  marked Complex.ofRealHom A a = 10*m^2 - 7*m + 1 ∧
  marked (Rat.castHom ℂ) A a = 7*m^2 - 7*m + 1 ∧
  N^2 = 12 * (marked Complex.ofRealHom A a - marked (Rat.castHom ℂ) A a)

/-- Product conclusions at level `k` for general real factors and dyadic examples. -/
@[expose] def atLevel (k : ℕ) : Prop :=
  (∀ (m : ℕ) (hm : 0 < m) (K : Matrix (Fin m) (Fin m) ℝ),
    realHadamard K → atMark k K (⟨0,hm⟩,0)) ∧
  ∀ r : ℕ, ∃ K : Matrix (Fin (2^r)) (Fin (2^r)) ℝ,
    realHadamard K ∧ atMark k K (0,0)

/-- Proposition 7 gives exact level eight and dephased gap `N²/12` at product order `N`. -/
@[expose] def statement : Prop := atLevel 8
end BHP7Printed
end
end

/-! The printed N-squared normalization for the order-25 block family. -/
section

namespace Butson.Quintic
open Filter
open scoped Topology

/-- The order of the ordinary word of height r, read as a real number. -/
@[expose] noncomputable def wordSize (r : ℕ) : ℝ := 25 ^ r

/-- A full absolute gap divided by the square of the order. -/
@[expose] noncomputable def printedGap (P : Profile) (r : ℕ) : ℝ :=
  |R P r - S P r| / (wordSize r) ^ 2

/-- The two densities, the rational share before and after dephasing,
and maximal limiting absolute gap among arbitrary five-block profiles. -/
@[expose] def quinticProposition : Prop :=
  Tendsto (fun r => R J r / (wordSize r) ^ 2) atTop (𝓝 (1 / 10)) ∧
  Tendsto (fun r => S J r / (wordSize r) ^ 2) atTop (𝓝 (1 / 6635520)) ∧
  Tendsto (fun r => S J r / R J r) atTop (𝓝 (1 / 663552)) ∧
  (∀ o : ∀ r : ℕ, Fin r → Index,
    (∀ᶠ r in atTop, 0 < R' J r (o r)) ∧
    Tendsto (fun r => S' J r (o r) / R' J r (o r)) atTop (𝓝 (1 / 663552))) ∧
  ∀ P : Profile, ∃ a b : ℝ,
    Tendsto (printedGap P) atTop (𝓝 a) ∧ Tendsto (printedGap J) atTop (𝓝 b) ∧ a ≤ b
end Butson.Quintic
end
section

/- Two separate printed conclusions. Only the ordinary powers occur here;
   P8 attaches its Fourier factor once, P12 varies the entire tuple. -/
noncomputable section
namespace BHPrintedPair.P8
open Filter
open scoped Real Topology ComplexConjugate

variable {I K : Type} [Fintype I] [Field K]

/-- Dimension over the coefficient field after fixing row and column `o`. -/
@[expose] def firstRank (σ : K →+* ℂ) (H : Matrix I I ℂ) (o : I) : ℕ :=
  Module.finrank K ↥(Submodule.span K (atFirst σ H o))

/-- The ratio has positive denominator eventually and leading term `9√(3/π) r^(-5/2)`. -/
@[expose] def share (E J : ℕ → ℕ) : Prop :=
  (∀ᶠ r in atTop, 0 < E r) ∧
    Tendsto (fun r : ℕ => (r : ℝ)^2 * Real.sqrt (r : ℝ) * ((J r : ℝ) / E r))
      atTop (𝓝 (9 * Real.sqrt (3 / π)))

/-- Leading constants for both full defects of the ordinary eighth-root powers. -/
@[expose] def bareDefects : Prop :=
  let E := fun r => fullRank Complex.ofRealHom (power r)
  let J := fun r => fullRank (Rat.castHom ℂ) (power r)
  Tendsto (fun r : ℕ => Real.sqrt (r : ℝ) * ((E r : ℝ) / (N r)^2))
      atTop (𝓝 (Real.sqrt 3 / (4 * Real.sqrt π))) ∧
    Tendsto (fun r : ℕ => (r : ℝ)^3 * ((J r : ℝ) / (N r)^2))
      atTop (𝓝 (27 / (4 * π)))

/-- Common leading term of the full and dephased shares without a Fourier factor. -/
@[expose] def bareShares : Prop :=
  share (fun r => fullRank Complex.ofRealHom (power r))
    (fun r => fullRank (Rat.castHom ℂ) (power r)) ∧
  share (fun r => firstRank Complex.ofRealHom (power r) (fun _ => 0))
    (fun r => firstRank (Rat.castHom ℂ) (power r) (fun _ => 0))

/-- Full and dephased shares with one Fourier factor of order `q` at each height. -/
@[expose] def withClock (q : ℕ) [NeZero q] : Prop :=
  share (fun r => fullRank Complex.ofRealHom (attached q r))
    (fun r => fullRank (Rat.castHom ℂ) (attached q r)) ∧
  share (fun r => firstRank Complex.ofRealHom (attached q r) ((fun _ => 0), 0))
    (fun r => firstRank (Rat.castHom ℂ) (attached q r) ((fun _ => 0), 0))

/-- The eighth-root asymptotics before and after adjoining a fixed Fourier factor. -/
@[expose] def eighthRootTower : Prop :=
  bareDefects ∧ bareShares ∧ ∀ (q : ℕ) [NeZero q], 8 ∣ q → withClock q
end BHPrintedPair.P8

namespace BHPrintedPair.P12
open Filter
open scoped Topology ComplexConjugate

/-- Residue labels for the five rows within each block. -/
abbrev F := Butson.Quintic.F
/-- Outer and inner coordinates of a row or column of the quintic seed. -/
abbrev Axis := F × F
/-- Index of an ordinary tensor power, with one pair of residues per factor. -/
abbrev Word (r : ℕ) := Fin r → Axis
/-- The five independent permutations in the order-25 family. -/
abbrev Tuple := F → Equiv.Perm F

/-- Transpose zero and one only in the block with outer label one. -/
@[expose] def swapAtOne (l t : Fin 5) : Fin 5 :=
  if l = 1 then (if t = 0 then 1 else if t = 1 then 0 else t) else t

/-- The constant word at the block origin used to fix both axes. -/
@[expose] def zeroWord (r : ℕ) : Word r := fun _ => (0,0)

/-- Complex matrices on the 25 pairs of residues. -/
abbrev Array25 := Matrix Axis Axis ℂ

/-- The fifth-root block matrix with inner permutations `π`. -/
@[expose] def board (π : Tuple) : Array25 := Matrix.of fun i j =>
  root ^ (i.1*j.1 + i.2*π i.1 j.2).val

/-- The order-25 seed with a single transposition in block one. -/
@[expose] def J : Array25 := Matrix.of fun i j =>
  root ^ (i.1*j.1 + i.2*(show F from swapAtOne i.1 j.2)).val

/-- Tensor the same order-25 matrix in every position. -/
@[expose] def ordinary (A : Array25) (r : ℕ) : Matrix (Word r) (Word r) ℂ :=
  Matrix.of fun i j => ∏ t : Fin r, A (i t) (j t)

variable {K : Type} [Field K]

/-- Phase velocities satisfying the linearized row equations of the tensor power. -/
@[expose] def equations (σ : K →+* ℂ) (A : Array25) (r : ℕ) : Set (Matrix (Word r) (Word r) K) :=
  {X | ∀ i k, i ≠ k →
    (∑ j, ordinary A r i j * conj (ordinary A r k j) * (σ (X i j) - σ (X k j))) = 0}

/-- Full defect over the field embedded by `σ`. -/
@[expose] def full (σ : K →+* ℂ) (A : Array25) (r : ℕ) : ℕ :=
  Module.finrank K ↥(Submodule.span K (equations σ A r))

/-- Defect with the zero word fixed on both axes. -/
@[expose] def markedDim (σ : K →+* ℂ) (A : Array25) (r : ℕ) : ℕ :=
  Module.finrank K ↥(Submodule.span K {X : Matrix (Word r) (Word r) K |
    X ∈ equations σ A r ∧ (∀ i, X i (zeroWord r) = 0) ∧ ∀ j, X (zeroWord r) j = 0})

/-- Absolute difference of full defects per entry of the tensor power. -/
@[expose] def density (A : Array25) (r : ℕ) : ℝ :=
  |(full Complex.ofRealHom A r : ℝ) - full (Rat.castHom ℂ) A r| / ((25 : ℝ)^r)^2

/-- The single transposition maximizes the limiting gap per entry over all permutation tuples. -/
@[expose] def maximal : Prop :=
  ∃ m : ℝ, Tendsto (density J) atTop (𝓝 m) ∧
    ∀ π : Tuple, ∃ x : ℝ, Tendsto (density (board π)) atTop (𝓝 x) ∧ x ≤ m

/-- Full real defect of the tensor power, as a real number. -/
@[expose] def R (A : Array25) (r : ℕ) : ℝ := (full Complex.ofRealHom A r : ℝ)
/-- Full rational defect of the tensor power, as a real number. -/
@[expose] def S (A : Array25) (r : ℕ) : ℝ := (full (Rat.castHom ℂ) A r : ℝ)

/-- Order of the height-`r` tensor power of an order-25 seed. -/
@[expose] def N (r : ℕ) : ℕ := 25 ^ r

/-- Proposition 12 combines both defect densities, both shares and the extremal gap. -/
@[expose] def quinticProposition : Prop :=
  Tendsto (fun r => R J r / (N r : ℝ)^2) atTop (𝓝 (1 / 10)) ∧
  Tendsto (fun r => S J r / (N r : ℝ)^2) atTop (𝓝 (1 / 6635520)) ∧
  Tendsto (fun r => S J r / R J r) atTop (𝓝 (1 / 663552)) ∧
  Tendsto (fun r => (markedDim (Rat.castHom ℂ) J r : ℝ) /
      (markedDim Complex.ofRealHom J r : ℝ)) atTop (𝓝 (1 / 663552)) ∧
  maximal
end BHPrintedPair.P12
end
end
section

/- Register the exact level of the single attached Fourier factor.
The original asymptotic clauses are kept without alteration. -/
noncomputable section
namespace BHPrintedPair.P8.ExactClock
/-- Least level of the matrices with one attached Fourier factor at every height. -/
@[expose] def levelsWith (expected : ℕ → ℕ) : Prop :=
  ∀ (q : ℕ) [NeZero q], 8 ∣ q → ∀ r : ℕ,
    IsLeast (BHP3Printed.levels (attached q r)) (expected q)

/-- Proposition 8 together with the exact levels of the Fourier extensions. -/
@[expose] def claim : Prop := eighthRootTower ∧ levelsWith id
end BHPrintedPair.P8.ExactClock
end
end

namespace ButsonDefectPowers
/-- Tensoring a real Hadamard matrix of positive order m with the order-six seed gives level
eight and quadratic dephased gap. The choices of m include every power of two. -/
theorem quadraticDirection : BHP7Printed.statement :=
  by sorry

/-- Full defect equivalents for the bare eighth-root powers. Both share equivalents also hold
with one attached Fourier factor at every fixed positive multiple q of eight. The attached
matrix has least level q, including height zero. -/
theorem eighthTensorPowers : BHPrintedPair.P8.ExactClock.claim :=
  by sorry

/-- Twelfth-root full real equivalent, rational upper order and the relative upper orders
after dephasing and ordinary Fourier-inflated powers. For every fixed positive multiple q of
twelve the inflated ordinary powers have exact level q at every positive height. -/
theorem twelfthRootPair : BHP9.Printed.ExactEdition.claim :=
  by sorry

/-- The order-25 seed with the transposition (0 1) in outer row 1, both
normalized defect limits, both relative shares and the maximum limiting absolute gap. -/
theorem quinticProfile : Butson.Quintic.quinticProposition :=
  by sorry
end ButsonDefectPowers
