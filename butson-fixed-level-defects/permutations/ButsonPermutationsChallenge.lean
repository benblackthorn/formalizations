module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Nat.Basic
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.Nat.Totient
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.Index
public import Mathlib.GroupTheory.Perm.Cycle.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
public import Mathlib.LinearAlgebra.Span.Defs
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.NumberTheory.Divisors
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
public import Mathlib.RingTheory.RootsOfUnity.Complex
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import Mathlib.Topology.Algebra.Group.Subgroup
public import Mathlib.Topology.Algebra.Star.Unitary
public import Mathlib.Topology.Instances.Matrix

/-! # Permutation seeds and growth of defect gaps
One permutation in a prime-square seed controls its two tangent dimensions.
The last estimates treat tensor products and a fixed swap in each nonexceptional
alphabet. The gap in the limit uses ordinary powers of that same seed. -/

public section

section

noncomputable section
namespace BHT11Amplify
open scoped ComplexConjugate

variable {I J : Type}

/-- Tensor product with the first matrix on the outer indices. -/
@[expose] def product (K : Matrix I I ℂ) (H : Matrix J J ℂ) : Matrix (I × J) (I × J) ℂ :=
  Matrix.of fun i j => K i.1 j.1 * H i.2 j.2

variable [Fintype I]

/-- Unit-modulus entries and mutually orthogonal rows of squared norm equal to the order. -/
@[expose] def hadamard (A : Matrix I I ℂ) : Prop :=
  (∀ i j, A i j * conj (A i j) = 1) ∧
  (∀ i, (∑ j, A i j * conj (A i j)) = (Fintype.card I : ℂ)) ∧
  ∀ i k, i ≠ k → (∑ j, A i j * conj (A k j)) = 0

/-- Dimension of the full tangent span over a field embedded in the complex numbers. -/
@[expose] def full {F : Type} [Field F] (σ : F →+* ℂ) (A : Matrix I I ℂ) : ℕ :=
  Module.finrank F ↥(Submodule.span F {X : Matrix I I F |
    ∀ i k, i ≠ k →
      (∑ j, A i j * conj (A k j) * (σ (X i j) - σ (X k j))) = 0})

/-- Full dimension of the rational phase solutions. -/
@[expose] def rational (A : Matrix I I ℂ) : ℕ := full (Rat.castHom ℂ) A

/-- Excess of the real tangent dimension over the rational one. -/
@[expose] def gap (A : Matrix I I ℂ) : ℕ := full Complex.ofRealHom A - rational A

/-- The tensor gap dominates the sum of each factor's gap times the other's rational dimension. -/
@[expose] def statement : Prop :=
  ∀ {S T : Type} [Fintype S] [Fintype T] [Nonempty S] [Nonempty T]
    (K : Matrix S S ℂ) (H : Matrix T T ℂ),
    hadamard K → hadamard H →
    gap (product K H) ≥ rational K * gap H + rational H * gap K

end BHT11Amplify
end
end

section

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
end

section

open scoped Butson.DisplayNumerals

/- A matrix letter is specified by its entries and
   no separately supplied lift, action, measure or local chart is an input. -/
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

/-! The two orbit counts of a single exceptional block, expressed by its return
permutations and the secant slopes at each centre. -/

section

namespace Butson.Secant

noncomputable section

variable {p : ℕ} [Fact p.Prime] (π : Equiv.Perm (ZMod p)) (c : ZMod p)

/-- Reflect in the permutation coordinates, then in the original coordinates. -/
@[expose] def rho : Equiv.Perm (ZMod p) :=
  (Equiv.subLeft (2 * c) : Equiv.Perm (ZMod p)) *
    (π⁻¹ * ((Equiv.subLeft (2 * π c) : Equiv.Perm (ZMod p)) * π))

/-- Every cycle of the return, including each fixed point as its own cycle. -/
abbrev Cycles := Quotient (Equiv.Perm.SameCycle.setoid (rho π c))

/-- Number of return cycles at the centre. -/
@[expose] def b : ℕ := Nat.card (Cycles π c)

/-- Secant slopes through the centre, viewed as units of the field. -/
@[expose] def D : Set (ZMod p)ˣ :=
  {d | ∃ y : ZMod p, y ≠ c ∧ (π c - π y) / (c - y) = (d : ZMod p)}

/-- The subgroup generated by all ordered ratios of secant slopes at this centre. -/
@[expose] def ratioGroup : Subgroup (ZMod p)ˣ :=
  Subgroup.closure {g | ∃ d ∈ D π c, ∃ d' ∈ D π c, g = d / d'}

/-- Index of the slope ratio subgroup. -/
@[expose] def m : ℕ := (ratioGroup π c).index

/-- Expression for the full real defect, before subtracting row and column phases. -/
@[expose] def realCount : ℕ := 2 * p ^ 2 - p + (p - 1) * ∑ x, b π x

/-- Expression for the full rational defect, before subtracting row and column phases. -/
@[expose] def rationalCount : ℕ := 3 * p ^ 2 - 2 * p + (p - 1) * ∑ x, m π x

/-- An affine permutation of the prime field. -/
@[expose] def IsAffine : Prop :=
  ∃ a t : ZMod p, a ≠ 0 ∧ ∀ x, π x = a * x + t

/-- Local cycle comparison, its parity constraint and equality in the total counts. -/
@[expose] def Comparison : Prop :=
  ∀ (q : ℕ) [Fact q.Prime], Odd q → ∀ σ : Equiv.Perm (ZMod q),
    (∀ x, m σ x + 1 ≤ b σ x ∧ Even (b σ x - 1)) ∧
    rationalCount σ ≤ realCount σ ∧
    (realCount σ = rationalCount σ → ∀ x, m σ x = b σ x - 1 ∧ Even (m σ x)) ∧
    (realCount σ = rationalCount σ ↔ IsAffine σ)

end

end Butson.Secant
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

/-! The exceptional permutation acts at row block zero. The matrix is in the
printed order, with rows `(s,a)` and columns `(t,j)`. The two marked dimensions
fix the first row and column of the phase velocities. -/

section

namespace Butson.Secant

open SheetMeasure.CurveRows (rows defects)
open scoped ComplexConjugate

/-- The single exceptional block over the prime field at the positive root. -/
@[expose] noncomputable def matrix {p : ℕ} [Fact p.Prime] (π : Equiv.Perm (ZMod p)) :
    Matrix (ZMod p × ZMod p) (ZMod p × ZMod p) ℂ :=
  Matrix.of fun i j =>
    Complex.exp (2 * (Real.pi : ℂ) * Complex.I / (p : ℂ)) ^
      (i.1 * j.1 + i.2 * (if i.1 = 0 then π j.2 else j.2)).val

/-- Both Gram identities, the level bound and both full and dephased defect formulas. -/
@[expose] def PhysicalRanks : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] (π : Equiv.Perm (ZMod p)),
    ((∀ i j, matrix π i j * conj (matrix π i j) = 1) ∧
      (∀ i k, (∑ j, matrix π i j * conj (matrix π k j)) =
        if i = k then (Fintype.card (ZMod p × ZMod p) : ℂ) else 0) ∧
      (∀ i k, (∑ j, matrix π j i * conj (matrix π j k)) =
        if i = k then (Fintype.card (ZMod p × ZMod p) : ℂ) else 0)) ∧
    (∀ i j, matrix π i j ^ p = 1) ∧
    Module.finrank ℝ (rows Complex.ofRealHom (matrix π)) = realCount π ∧
    Module.finrank ℚ (rows (Rat.castHom ℂ) (matrix π)) = rationalCount π ∧
    defects (matrix π) (0, 0) =
      (realCount π - (2 * p ^ 2 - 1), rationalCount π - (2 * p ^ 2 - 1))

end Butson.Secant
end

section

open scoped Butson.DisplayNumerals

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

/-! The exceptional permutation interchanges zero and one. -/

section

namespace Butson.Transposition

open Equiv Secant BHT10Inversion

/-- The return cycles and slope indices at each centre for the transposition. -/
@[expose] def LocalCounts : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], 5 ≤ p →
    let π : Perm (ZMod p) := swap 0 1
    (∀ c, c = 0 ∨ c = 1 → b π c = 3 ∧ m π c = 1) ∧
    (∀ c, c ≠ 0 → c ≠ 1 →
      let τ := swap (2 * c) (2 * c - 1)
      rho π c = τ * π ∧
      (2 * c = 1 → τ = π ∧ b π c = p) ∧
      (2 * c ≠ 1 → Perm.Disjoint τ π ∧ b π c = p - 2) ∧
      ∃ t : (ZMod p)ˣ, (t : ZMod p) = (c - 1) / c ∧
        D π c = {1, t, t⁻¹} ∧ ratioGroup π c = Subgroup.zpowers t ∧
        m π c * orderOf t = p - 1)

/-- Both sums over centres and the resulting expressions after subtracting the phases. -/
@[expose] def Totals : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], 5 ≤ p →
    let π : Perm (ZMod p) := swap 0 1
    (∑ c, b π c) = p ^ 2 - 4 * p + 12 ∧
    (∑ c, m π c) = gamma (p - 1) - p + 3 ∧
    realCount π - (2 * p ^ 2 - 1) = (p - 1) * (p ^ 2 - 4 * p + 11) ∧
    rationalCount π - (2 * p ^ 2 - 1) = (p - 1) * (gamma (p - 1) + 2)

end Butson.Transposition
end

/-! The two marked formulae concern the literal order-p² arrays.
The exceptional block sits in the outer row indexed by zero. -/

section

namespace Butson.Secant

open Equiv SheetMeasure.CurveRows BHT10Inversion

/-- The exact dimensions after fixing both axes for inversion and for a single swap. -/
@[expose] def MarkedExamples : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], 5 ≤ p →
    defects (matrix (Equiv.inv (ZMod p))) (0, 0) =
      (4 * (p - 1)^2, 2 * p * (p - 1)) ∧
    defects (matrix (swap (0 : ZMod p) 1)) (0, 0) =
      ((p - 1) * (p ^ 2 - 4 * p + 11), (p - 1) * (gamma (p - 1) + 2))

end Butson.Secant
end

/-! Local return counts and slope indices for inversion fixing zero. -/

section

namespace Butson.Secant

/-- Inversion has one pair of local counts at zero and another at every other centre. -/
@[expose] def InversionCounts : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], 5 ≤ p →
    b (Equiv.inv (ZMod p)) 0 = p ∧ m (Equiv.inv (ZMod p)) 0 = 2 ∧
    ∀ c : ZMod p, c ≠ 0 → b (Equiv.inv (ZMod p)) c = 3 ∧ m (Equiv.inv (ZMod p)) c = 1

end Butson.Secant
end

/-! Limits over the cofinite filter on the primes let the alphabet vary.
The maximum runs over every choice of the exceptional permutation. -/

section

namespace Butson.Secant

open Equiv Filter BHT10Inversion
open scoped Topology

noncomputable section

/-- Difference of the two full counts. -/
@[expose] def gap {p : ℕ} [Fact p.Prime] (π : Perm (ZMod p)) : ℕ :=
  realCount π - rationalCount π

/-- The largest gap in the one-permutation family at the given prime. -/
@[expose] def maximumGap (p : ℕ) [Fact p.Prime] : ℕ :=
  Finset.univ.sup (fun π : Perm (ZMod p) => gap π)

/-- The transposition's two full counts as functions of a varying prime. -/
@[expose] def swapCounts (p : Nat.Primes) : ℕ × ℕ :=
  let π : Perm (ZMod p.val) := swap 0 1
  (@realCount p.val ⟨p.property⟩ π, @rationalCount p.val ⟨p.property⟩ π)

/-- The same counts after subtracting the row and column phases. -/
@[expose] def swapDephased (p : Nat.Primes) : ℕ × ℕ :=
  let a := 2 * p.val ^ 2 - 1
  ((swapCounts p).1 - a, (swapCounts p).2 - a)

/-- Divisor bounds for the sum of the gcds, including the term at residue zero. -/
@[expose] def GammaEstimate : Prop :=
  (∀ n : ℕ,
    gamma n ≤ n * n.divisors.card ∧
    (n : ℝ) * n.divisors.card ≤ 2 * n * Real.sqrt n) ∧
  Tendsto (fun n : ℕ => (gamma n : ℝ) / (n : ℝ) ^ 2) atTop (𝓝 0)

/-- Pointwise bounds on both local counts and on the largest full gap. -/
@[expose] def GapBound : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], Odd p →
    (∀ π : Perm (ZMod p), (∀ c, b π c ≤ p ∧ 1 ≤ m π c) ∧ gap π ≤ maximumGap p) ∧
    maximumGap p ≤ p * (p - 1) * (p - 2)

/-- Cubic growth of the transposition gap and the maximum, and both vanishing shares. -/
@[expose] def PrimeLimits : Prop :=
  Tendsto (fun p : Nat.Primes => ((swapCounts p).1 : ℝ) / (p.val : ℝ) ^ 3)
    cofinite (𝓝 1) ∧
  Tendsto (fun p : Nat.Primes => ((swapCounts p).2 : ℝ) / (p.val : ℝ) ^ 3)
    cofinite (𝓝 0) ∧
  Tendsto (fun p : Nat.Primes => ((swapCounts p).2 : ℝ) / (swapCounts p).1)
    cofinite (𝓝 0) ∧
  Tendsto (fun p : Nat.Primes => ((swapDephased p).2 : ℝ) / (swapDephased p).1)
    cofinite (𝓝 0) ∧
  Tendsto (fun p : Nat.Primes =>
    ((@gap p.val ⟨p.property⟩ (swap 0 1)) : ℝ) / (p.val : ℝ) ^ 3) cofinite (𝓝 1) ∧
  Tendsto (fun p : Nat.Primes =>
    ((@maximumGap p.val ⟨p.property⟩) : ℝ) / (p.val : ℝ) ^ 3) cofinite (𝓝 1)

end

end Butson.Secant
end

/-! The displayed finite comparison at seven, with both permutations fixed. -/

section

namespace Butson.Secant

open Equiv

/-- Primality of the level in the finite comparison. -/
abbrev sevenPrime : Fact (Nat.Prime 7) := ⟨Nat.prime_seven⟩
attribute [local instance] sevenPrime

/-- The displayed permutation takes 3 to 4, 4 to 6 and 6 to 3. -/
@[expose] def sevenExample : Perm (ZMod 7) := swap 3 4 * swap 4 6

/-- The transposition has strictly smaller gap than another single exceptional block. -/
@[expose] def SevenComparison : Prop :=
  let τ : Perm (ZMod 7) := swap 0 1
  (List.range 7).map (fun k => (sevenExample k).val) = [0, 1, 2, 4, 6, 5, 3] ∧
  realCount sevenExample = 289 ∧ rationalCount sevenExample = 181 ∧
  gap sevenExample = 108 ∧ realCount τ = 289 ∧ rationalCount τ = 199 ∧
  gap τ = 90 ∧ gap τ < gap sevenExample ∧ gap τ < maximumGap 7

end Butson.Secant
end

/-! Secant slopes for the exceptional block permutation over a prime field. -/

section

namespace Butson

/-- A single quadratic character value for all secant slopes forces an affine permutation. -/
@[expose] def SecantRigidity : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], Odd p → ∀ π : Equiv.Perm (ZMod p),
    (∃ ε : ℤ, ∀ x y : ZMod p, x ≠ y →
      quadraticChar (ZMod p) ((π x - π y) / (x - y)) = ε) →
    ∃ a b : ZMod p, a ≠ 0 ∧ ∀ x, π x = a * x + b

end Butson
end

/-! The cyclic pair and its even-alphabet border on the printed axes. -/

section

noncomputable section

namespace BHInversionBorder

open BHT10Inversion (Axis seed tone)
open BHT11Amplify (hadamard)
open scoped ComplexConjugate

/-- The two copies of zero used as marks belong to the upper and left blocks.
Every positive and negative letter occurs at a specified site. -/
@[expose] def normalized (p : ℕ) : Prop :=
  (∀ i, seed p i (false, 0) = 1) ∧ (∀ j, seed p (false, 0) j = 1) ∧
  ∀ x : ZMod p, seed p (false, x) (false, 1) = tone x ∧
    seed p (true, x) (true, 1) = -tone x

/-- Cyclic positions excluding the two border slots. -/
abbrev Cycle (p : ℕ) := ZMod (p - 1)

/-- One border slot added to each of the two cyclic halves. -/
abbrev Positions (p : ℕ) := Bool × Option (Cycle p)

variable {p : ℕ}

/-- Label a core position with the corresponding power of the generator. -/
@[expose] def label (g : (ZMod p)ˣ) (j : Cycle p) : ZMod p := ↑(g ^ j.val)

/-- The same word occurs in both halves. -/
@[expose] def sequence (g : (ZMod p)ˣ) (j : Cycle p) : ℂ := tone (label g j)

/-- Even-alphabet parameters of equation (8) of Kotsireas, Liu and Winterhof. -/
@[expose] def parameters (a b : ℂ) : ℂ × ℂ :=
  ((a - b - conj a - conj b) / 2, (b - a - conj a - conj b) / 2)

/-- With both parameters one, the upper blocks are identical circulants.
The lower pair uses the conjugate transpose and a negated right block. -/
@[expose] def border (S : Cycle p → ℂ) : Matrix (Positions p) (Positions p) ℂ :=
  Matrix.of fun i j =>
    let z := match i.2, j.2 with
      | some r, some c => if i.1 then conj (S (r - c)) else S (c - r)
      | _, _ => 1
    if i.1 && j.1 then -z else z

/-- Explicit bijections send each added slot to zero on its own half. -/
@[expose] def identifies (g : (ZMod p)ˣ) : Prop :=
  ∃ R C : Positions p ≃ Axis p,
    (∀ b, R (b, none) = (b, 0) ∧ C (b, none) = (b, 0)) ∧
    (∀ r, R (false, some r) = (false, label g (-r)) ∧
      R (true, some r) = (true, -label g r)) ∧
    (∀ b c, C (b, some c) = (b, label g c)) ∧
    border (sequence g) = (seed p).submatrix R C

/-- Periodic autocorrelation with the shifted letter conjugated. -/
@[expose] def correlation [NeZero (p - 1)] (S : Cycle p → ℂ) (s : Cycle p) : ℂ :=
  ∑ j, S j * conj (S (j + s))

/-- The repeated word is an even-alphabet Legendre pair. -/
@[expose] def cyclicPair [Fact p.Prime] [NeZero (p - 1)] (g : (ZMod p)ˣ) : Prop :=
  let S := sequence g
  let a := ∑ j, S j
  Fintype.card (Cycle p) = p - 1 ∧ Even (2 * p) ∧ (∀ j, S j ^ (2 * p) = 1) ∧
    a = -1 ∧ parameters a a = (1, 1) ∧
    (∀ s : Cycle p, s ≠ 0 →
      correlation S s = (∑ x : (ZMod p)ˣ, tone ((1 - label g s) * (x : ZMod p))) ∧
      correlation S s = -1 ∧ correlation S s + correlation S s = -2) ∧
    identifies g

/-- The construction works for every generator and such a generator exists. -/
@[expose] def claim : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], 5 ≤ p →
    let _ : NeZero (p - 1) := ⟨Nat.sub_ne_zero_of_lt (Fact.out : p.Prime).one_lt⟩
    hadamard (seed p) ∧ normalized p ∧ (∀ i j, seed p i j ^ (2 * p) = 1) ∧
      (∃ g : (ZMod p)ˣ, orderOf g = p - 1) ∧
      ∀ g : (ZMod p)ˣ, orderOf g = p - 1 → cyclicPair g

end BHInversionBorder
end
end

/-! The inversion seed at five and its Walsh amplifications. -/

section

noncomputable section

namespace BHInversionWalsh

open BHT11Amplify (hadamard product gap)
open BHT10Inversion (Axis seed)
open Butson.SheetMeasure.CurveRows (attainable)

/-- Real Walsh signs, viewed as complex entries. -/
@[expose] def walsh (r : ℕ) : Matrix (Fin r → Bool) (Fin r → Bool) ℂ :=
  Matrix.of fun i j => ∏ t, if i t && j t then (-1 : ℂ) else 1

/-- The exact level allows independent row and column phases on the whole
tensor product. The gap is the difference of the two full defects. -/
@[expose] def claim : Prop :=
  let H := seed 5
  hadamard H ∧ BHInversionBorder.normalized 5 ∧ IsLeast (attainable H) 10 ∧ gap H = 5 ∧
  ∀ r : ℕ, Fintype.card (Fin r → Bool) = 2 ^ r ∧ hadamard (walsh r) ∧
    Fintype.card (Axis 5 × (Fin r → Bool)) = 10 * 2 ^ r ∧ hadamard (product H (walsh r)) ∧
    IsLeast (attainable (product H (walsh r))) 10 ∧ gap (product H (walsh r)) ≥ 5 * 2 ^ r

end BHInversionWalsh
end
end

/-! Statements about amplification, the exceptional row and the two inversion examples. -/

section

namespace BHPrime

open BHT11Amplify (gap rational hadamard)
open Butson

/-- Two arbitrary factors and a power of a single factor. -/
@[expose] def amplification : Prop :=
  BHT11Amplify.statement ∧
  ∀ {I : Type} [Fintype I] [Nonempty I] (H : Matrix I I ℂ),
    hadamard H → ∀ r : ℕ, gap (BHT1TensorStatement.power H r) ≥
      r * rational H ^ (r-1) * gap H

/-- Dephased inversion border and the powers of two in the order-five example. -/
@[expose] def borders : Prop :=
  BHInversionBorder.claim ∧ BHInversionWalsh.claim

/-- Interpolation at a prime and the comparison of the corresponding counts. -/
@[expose] def rigidity : Prop :=
  SecantRigidity ∧ Secant.Comparison

/-- The marked matrices and both counts, before and after dephasing. -/
@[expose] def examples : Prop :=
  Secant.InversionCounts ∧ Transposition.LocalCounts ∧ Transposition.Totals ∧
    Secant.MarkedExamples

/-- Bounds, limiting ratios and the comparison at seven. -/
@[expose] def estimates : Prop :=
  Secant.GammaEstimate ∧ Secant.GapBound ∧ Secant.PrimeLimits ∧ Secant.SevenComparison

end BHPrime
end

section

namespace Butson.PrimeProduct
open BHT11Amplify
noncomputable section

variable {p : ℕ} [Fact p.Prime]

/-- The block matrix with one arbitrary permutation per outer row. -/
@[expose] def base (ζ : ℂ) (π : ZMod p → Equiv.Perm (ZMod p)) :
    Matrix (ZMod p × ZMod p) (ZMod p × ZMod p) ℂ :=
  Matrix.of fun i j => ζ ^ (i.1 * j.1 + i.2 * π i.1 j.2).val

/-- The seed tensored with r copies of the Fourier matrix of order p. -/
@[expose] def product (ζ : ℂ) (π : ZMod p → Equiv.Perm (ZMod p)) (r : ℕ) :
    Matrix ((ZMod p × ZMod p) × (Fin r → ZMod p)) ((ZMod p × ZMod p) × (Fin r → ZMod p)) ℂ :=
  Matrix.of fun i j => base ζ π i.1 j.1 * ∏ k : Fin r, ζ ^ (i.2 k * j.2 k).val

/-- Both full defect formulas, written additively to avoid truncated subtraction. -/
@[expose] def Exact : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (ζ : ℂ), IsPrimitiveRoot ζ p →
  ∀ (π : ZMod p → Equiv.Perm (ZMod p)) (r : ℕ),
    let M := p ^ r
    let w := p * (p - 1)
    full Complex.ofRealHom (product ζ π r) + w * M^2 =
      full Complex.ofRealHom (base ζ π) * M^2 + w * M ∧
    full (Rat.castHom ℂ) (product ζ π r) + w * M^2 =
      full (Rat.castHom ℂ) (base ζ π) * M^2 + w * M

end
end Butson.PrimeProduct
end

section

noncomputable section
namespace BHT11Levels
open BHT11Amplify
export Butson.SheetMeasure.CurveRows (attainable)

/-- Universal equality of full real and rational defects for the chosen root alphabet. -/
@[expose] def equalAt (q : ℕ) : Prop :=
  ∀ (I : Type) [Fintype I] [Nonempty I] (H : Matrix I I ℂ),
    (∀ i j, H i j ^ q = 1) → hadamard H →
    full Complex.ofRealHom H = rational H

/-- The five candidate alphabet sizes for universal equality. -/
@[expose] def exceptional (q : ℕ) : Prop :=
  q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 6

/-- Two level residues followed by a word over a prime divisor of the level. -/
abbrev Axis (q p r : ℕ) := (ZMod q × ZMod q) × (Fin r → ZMod p)

/-- Exact-level family with the seed lower bound and eventual gap comparable to squared order. -/
@[expose] def witness (q p C R : ℕ) [NeZero q] [pn : NeZero p]
    (X : ∀ r : ℕ, Matrix (Axis q p r) (Axis q p r) ℂ) : Prop :=
  Nat.totient q * (Nat.totient q - 3) ≤ gap (X 0) ∧
  ∀ r : ℕ,
    Fintype.card (Axis q p r) = q^2 * p^r ∧
    (∀ i j, X r i j ^ q = 1) ∧ hadamard (X r) ∧
    IsLeast (attainable (X r)) q ∧
    (R ≤ r → (q^2 * p^r)^2 ≤ C * gap (X r) ∧
      gap (X r) ≤ C * (q^2 * p^r)^2)

/-- Theorem 11 gives the equality classification and quadratic gaps at nonexceptional levels. -/
@[expose] def earlier (q : ℕ) [NeZero q] : Prop :=
  (equalAt q ↔ exceptional q) ∧
  (¬ exceptional q →
    ∃ C R : ℕ, 0 < C ∧ ∀ (p : ℕ) (pp : p.Prime), p ∣ q →
      ∃ X : ∀ r : ℕ, Matrix (Axis q p r) (Axis q p r) ℂ,
        witness (pn := ⟨pp.ne_zero⟩) q p C R X)

end BHT11Levels
end
end

section

noncomputable section
namespace BHT11SwapDensity
open BHT1TensorStatement
open Filter
open scoped Topology

variable {q : ℕ}

/-- Only the fibre at row index zero exchanges zero and one. -/
@[expose] def fibre (s : ZMod q) : Equiv.Perm (ZMod q) :=
  if s = 0 then Equiv.swap 0 1 else 1

/-- The seed of order q², with outer and inner indices on each axis. -/
@[expose] def seed (q : ℕ) (ζ : ℂ) : Matrix (ZMod q × ZMod q) (ZMod q × ZMod q) ℂ :=
  Matrix.of fun i j => ζ ^ (i.1 * j.1 + i.2 * fibre i.1 j.2).val

/-- The pullback reads Fourier coordinates in the order (s, δ, y, x). -/
@[expose] def step (u : (ZMod q)ˣ)
    (p : ZMod q × ZMod q × ZMod q × ZMod q) : ZMod q × ZMod q × ZMod q × ZMod q :=
  let (s, δ, y, x) := p
  let v := (↑(u⁻¹) : ZMod q)
  let r := s - v * δ
  let j := (fibre s).symm (fibre s y + v * x)
  (r, δ, j, (u : ZMod q) * (fibre r j - fibre r y))

/-- Column of the inverse partial Fourier transform in the physical phase coordinates. -/
@[expose] def column (ζ : ℂ) (p : ZMod q × ZMod q × ZMod q × ZMod q)
    (i : (ZMod q × ZMod q) × (ZMod q × ZMod q)) : ℂ :=
  let (s, δ, y, x) := p
  let ((r, a), (t, j)) := i
  if r = s ∧ j = y then ((q : ℂ)^2)⁻¹ * ζ ^ (a*x - δ*t).val else 0

variable [NeZero q]

/-- All generators act by pullback in one set of Fourier coordinates. -/
@[expose] def permutationModel (ζ : ℂ) (G : Subgroup (Ambient (ZMod q × ZMod q))) : Prop :=
  ∃ e : G →* Equiv.Perm (ZMod q × ZMod q × ZMod q × ZMod q), Function.Injective e ∧
    (∀ (g : G) (p : ZMod q × ZMod q × ZMod q × ZMod q),
      g.val.val.mulVec (column ζ p) = column ζ (e g p)) ∧
    ∀ u : (ZMod q)ˣ, ∃ g : G, g.val.val = direction (seed q ζ) u ∧
      ∀ p : (ZMod q × ZMod q × ZMod q × ZMod q), e g (step u p) = p

/-- The signed gap of the ordinary tensor power divided by the square of its order. -/
@[expose] def density (q : ℕ) [NeZero q] (ζ : ℂ) (r : ℕ) : ℝ :=
  (full Complex.ofRealHom (seed q ζ) r - full (Rat.castHom ℂ) (seed q ζ) r) /
    (((q : ℝ)^2)^r)^2

/-- Action, group order comparison and limiting gap for this root. -/
@[expose] def limitAt (q : ℕ) [NeZero q] (ζ : ℂ) : Prop :=
  let H := seed q ζ
  let G := joint q H
  let C := cyclic q H G
  let L := 1 / (Nat.card C : ℝ) - 1 / (Nat.card G : ℝ)
  permutationModel ζ G ∧ Finite ↥G ∧ Finite ↥C ∧ C < ⊤ ∧
    0 < L ∧ Tendsto (density q ζ) atTop (𝓝 L)

/-- One swap seed has the initial totient gap and positive limiting gap. -/
@[expose] def claim : Prop :=
  ∀ (q : ℕ) [NeZero q], ¬ BHT11Levels.exceptional q → ∀ ζ : ℂ, IsPrimitiveRoot ζ q →
    q.totient * (q.totient - 3) ≤ BHT11Amplify.gap (seed q ζ) ∧ limitAt q ζ

end BHT11SwapDensity
end
end

namespace ButsonPermutations

/-- Prime permutation matrices, their actual tangent dimensions and the two dephased defects. -/
theorem physical_ranks : Butson.Secant.PhysicalRanks :=
  by sorry

/-- Prime interpolation and comparison of the two permutation counts. -/
theorem rigidity_verified : BHPrime.rigidity :=
  by sorry

/-- Local and total counts for inversion and transposition, including marked matrices. -/
theorem examples_verified : BHPrime.examples :=
  by sorry

/-- The slope bounds, gap estimates, prime limits and comparison at seven. -/
theorem estimates_verified : BHPrime.estimates :=
  by sorry

/-- The dephased inversion border and the Walsh products at five. -/
theorem borders_verified : BHPrime.borders :=
  by sorry

/-- Both dimension identities for the prime-square seed and its Fourier products. -/
theorem prime_product : Butson.PrimeProduct.Exact :=
  by sorry

/-- Bounds for the defect gap of two factors and of an arbitrary tensor power. -/
theorem amplification_verified : BHPrime.amplification :=
  by sorry

/-- The same seed has exact level q, the totient lower bound and a positive limiting gap. -/
theorem swap_density : ∀ (q : ℕ) [NeZero q], ¬ BHT11Levels.exceptional q → ∀ ζ : ℂ, IsPrimitiveRoot ζ q →
    let H := BHT11SwapDensity.seed q ζ
    BHT11Amplify.hadamard H ∧ IsLeast (BHT11Levels.attainable H) q ∧
      q.totient * (q.totient - 3) ≤ BHT11Amplify.gap H ∧ BHT11SwapDensity.limitAt q ζ :=
  by sorry

end ButsonPermutations
