module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Nat.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Dynamics.PeriodicPts.Defs
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.Defs
public import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
public import Mathlib.LinearAlgebra.Span.Defs
public import Mathlib.RingTheory.RootsOfUnity.Complex
public import Mathlib.SetTheory.Cardinal.Finite

/-! # Power moments and twist orders for fifth-root matrices
A profile is a list of five permutations of the field with five elements.
The two actions below measure the real and rational defects of tensor powers.
The class statements concern matrices given by profiles. -/

public section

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

/-! Full and dephased defects of the ordinary powers at order five squared. -/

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

/-! Ordinary tensor powers in the profile calculations. -/

section

namespace Butson.FifthInflation

variable {I : Type}

/-- Ordinary powers. There is no conjugation on alternate sites. -/
@[expose] noncomputable def ordinary (A : Matrix I I ℂ) (r : ℕ) :
    Matrix (Fin r → I) (Fin r → I) ℂ :=
  fun a b => ∏ s : Fin r, A (a s) (b s)

end Butson.FifthInflation
end

/-! Ordinary powers of the block matrix at five, in the original positive phase convention. -/

section

open scoped Butson.DisplayNumerals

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

/-! The printed N-squared normalization for the order-25 block family. -/


section

open scoped Butson.DisplayNumerals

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

open scoped Butson.DisplayNumerals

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
namespace BHT11FifthGap
open BHT11Amplify
open scoped ComplexConjugate

/-- Two residues modulo five indexing one site of the order-25 seed. -/
abbrev Base := ZMod 5 × ZMod 5
/-- A seed site with an additional length-`r` word of quintic Fourier indices. -/
abbrev Axis (r : ℕ) := Base × (Fin r → ZMod 5)

/-- Chosen primitive fifth root for all factors in the exact gap formula. -/
@[expose] def root : ℂ := BHP3Rect.Numbered.fifthRoot

/-- Tensor the order-25 matrix with a Fourier matrix on each added word coordinate. -/
@[expose] def board (H : Matrix Base Base ℂ) (r : ℕ) : Matrix (Axis r) (Axis r) ℂ :=
  Matrix.of fun i j =>
    H i.1 j.1 * ∏ t : Fin r, root ^ (i.2 t * j.2 t).val

/-- Dimension of the seed tangent span with the zero pair as both marked indices. -/
@[expose] def marked {F : Type} [Field F] (σ : F →+* ℂ) (H : Matrix Base Base ℂ) : ℕ :=
  Module.finrank F ↥(Submodule.span F {X : Matrix Base Base F |
    (∀ i k, i ≠ k →
      (∑ j, H i j * conj (H k j) * (σ (X i j) - σ (X k j))) = 0) ∧
    (∀ i, X i (0,0) = 0) ∧ ∀ j, X (0,0) j = 0})

/-- Existence of a quintic seed with dephased defects 64 and 40 and product gap density `24/625`. -/
@[expose] def printed : Prop :=
  ∃ H : Matrix Base Base ℂ,
    Fintype.card Base = 25 ∧ (∀ i j, H i j ^ 5 = 1) ∧ hadamard H ∧
    (marked Complex.ofRealHom H, marked (Rat.castHom ℂ) H) = (64,40) ∧
    ∀ r : ℕ, 625 * full Complex.ofRealHom (board H r) =
      625 * full (Rat.castHom ℂ) (board H r) + 24 * Fintype.card (Axis r)^2

end BHT11FifthGap
end
end

/-! Finite quintic formulas in the printed row convention. The joint image
is taken over all words of nonzero field elements, with the rightmost
element acting first. Both the counts and the moments use distinct maps. -/

section

namespace Butson.Fifth.Public

open Quintic Equiv Filter
open scoped Topology ComplexConjugate Classical

noncomputable section

local notation "Mode" => F × F × F × F

/-- One update of the four coupled mode coordinates with twisting unit u. -/
@[expose] def step (π : Profile) (u : Fˣ) (x : Mode) : Mode :=
  let t := (π x.2.1).symm (π x.2.1 x.1 - u.inv * x.2.2.2)
  let k := x.2.1 - u.inv * x.2.2.1
  (t, k, x.2.2.1, u.val * (π k x.1 - π k t))

/-- The complete set of joint actions, with the empty word included. -/
@[expose] def actions (π : Profile) : Set (Mode → Mode) :=
  Set.range fun w : List Fˣ => fun x => w.foldr (step π) x

/-- Number of distinct powers of the identity twist. -/
@[expose] def order (π : Profile) : ℕ :=
  Nat.card ↥(Set.range fun n : ℕ => (step π 1)^[n])

/-- Number of fixed modes of a map. -/
@[expose] def fixedCount (f : Mode → Mode) : ℕ := Nat.card {x : Mode // f x = x}

/-- Sum of powered fixed point counts for all distinct joint actions of J. -/
@[expose] def jointMoment (r : ℕ) : ℝ :=
  ∑ g : ↥(actions J), (fixedCount g.val : ℝ) ^ r

/-- Number of modes in cycles of length k. -/
@[expose] def periodic (k : ℕ) : ℕ :=
  Nat.card {x : Mode // Function.minimalPeriod (step J 1) x = k}

/-- Cycle multiplicities and all fixed point counts for the ten rotations. -/
@[expose] def CyclicProfile : Prop :=
  periodic 1 = 25 ∧ periodic 5 = 5 * 56 ∧ periodic 10 = 10 * 32 ∧
  (∀ x : Mode, Function.minimalPeriod (step J 1) x ∈ ({1, 5, 10} : Set ℕ)) ∧
  ∀ n : ℕ, fixedCount ((step J 1)^[n]) = if 10 ∣ n then 625 else if 5 ∣ n then 305 else 25

/-- Full and dephased moments, with real subtraction including the empty tensor. -/
@[expose] def PowerMoments : Prop :=
  (∀ r : ℕ, R J r = (625 ^ r + 305 ^ r + 8 * 25 ^ r) / 10 ∧
    S J r = jointMoment r / 6635520 ∧
    ∀ o : Fin r → Index,
      R' J r o = (625 ^ r + 305 ^ r - 12 * 25 ^ r) / 10 + 1 ∧
      S' J r o = jointMoment r / 6635520 - (2 * 25 ^ r - 1)) ∧
  R J 1 = 113 ∧ S J 1 = 89 ∧ R J 2 = 48865 ∧ S J 2 = 24625

/-- The zeroth output permutation is the identity and each output fixes 0 and 1. -/
@[expose] def normalized (π : Profile) : Prop :=
  π 0 = Equiv.refl F ∧ ∀ k, π k 0 = 0 ∧ π k 1 = 1

/-- Number of labelled arrangements attaining a given pair of full defects. -/
@[expose] def frequency (e j : ℕ) : ℕ :=
  Nat.card {π : Subtype normalized // R π.val 1 = e ∧ S π.val 1 = j}

/-- Exact distribution on normalized seeds and maximum gap on all profiles. -/
@[expose] def Distribution : Prop :=
  Nat.card (Subtype normalized) = 1296 ∧
  frequency 77 69 = 400 ∧ frequency 81 69 = 620 ∧ frequency 85 69 = 200 ∧
  frequency 89 69 = 50 ∧ frequency 113 89 = 25 ∧ frequency 145 145 = 1 ∧
  R J 1 - S J 1 = 24 ∧ ∀ π : Profile, 0 ≤ R π 1 - S π 1 ∧ R π 1 - S π 1 ≤ 24

/-- Orders five and ten and the lower bound in the remaining cases. -/
@[expose] def OrderCases : Prop :=
  Nat.card {π : Subtype normalized // order π.val = 5} = 1 ∧
  Nat.card {π : Subtype normalized // order π.val = 10} = 25 ∧
  ∀ π : Subtype normalized, (order π.val = 5 ∧ π.val = fun _ => Equiv.refl F) ∨
    (order π.val = 10 ∧ ∃ k : F, ∃ σ : Perm F,
      ¬affine (π.val k) σ ∧ ∀ i, i ≠ k → π.val i = σ) ∨ 40 ≤ order π.val

/-- A nonaffine permutation of the five residues. -/
@[expose] def nonaffine (σ : Perm F) : Prop := ¬affine σ (Equiv.refl F)

/-- The hundred nonaffine permutations are exactly the double orbit of the swap. -/
@[expose] def DoubleOrbit : Prop :=
  Nat.card (Subtype nonaffine) = 100 ∧
  ∀ σ : Perm F, nonaffine σ ↔
    ∃ a b c d : F, a ≠ 0 ∧ c ≠ 0 ∧ ∀ x, σ x = a * swap 0 1 (c * x + d) + b

/-- The inversion seed has the transposition of 2 and 3 in block one. -/
@[expose] def inverseSeed : Profile :=
  Function.update (fun _ => Equiv.refl F) 1 (swap 2 3)

/-- The exact row phase and common inner column translation between the two seeds. -/
@[expose] def InversionChange : Prop :=
  (∀ x : F, inverseSeed 1 x = x⁻¹) ∧
  ∀ s a t y : F, matrix inverseSeed (s, a) (t, y) =
    ZMod.stdAddChar (a * 2) * matrix J (s, a) (t, y - 2)

/-- The two full ranks for the printed seed with r independent Fourier factors. -/
@[expose] def productRanks (π : Profile) (r : ℕ) : ℕ × ℕ :=
  (BHT11Amplify.full Complex.ofRealHom (BHT11FifthGap.board (matrix π) r),
    BHT11Amplify.full (Rat.castHom ℂ) (BHT11FifthGap.board (matrix π) r))

/-- Sharp normalized gap after adjoining Fourier factors and the limiting rational share. -/
@[expose] def FourierPartner : Prop :=
  (∀ (π : Profile) (r : ℕ),
    ((productRanks π r).1 : ℝ) - (productRanks π r).2 = (R π 1 - S π 1) * (5 ^ r) ^ 2 ∧
    625 * (((productRanks π r).1 : ℝ) - (productRanks π r).2) ≤ 24 * (25 * 5 ^ r) ^ 2) ∧
  ∀ π : Profile, π = J ∨ π = inverseSeed →
    (∀ r : ℕ, productRanks π r =
      (93 * (5 ^ r) ^ 2 + 20 * 5 ^ r, 69 * (5 ^ r) ^ 2 + 20 * 5 ^ r)) ∧
    Tendsto (fun r => ((productRanks π r).2 : ℝ) / (productRanks π r).1) atTop (𝓝 (23 / 31))

/-- Ordinary row and column equivalence in the printed coordinates. -/
@[expose] def equivalent (π τ : Profile) : Prop :=
  ∃ (r c : Perm Index) (a b : Index → ℂ),
    (∀ i, a i * conj (a i) = 1) ∧ (∀ j, b j * conj (b j) = 1) ∧
    ∀ i j, matrix τ i j = a i * b j * matrix π (r i) (c j)

/-- Explicit common input change and individual affine output changes. -/
@[expose] def Normalization : Prop :=
  ∀ π : Profile, ∃ ν : Subtype normalized, ∃ a : F → Fˣ, ∃ b : F → F,
    a 0 = 1 ∧ b 0 = 0 ∧
    (∀ i x, ν.val i x = (a i).val * π i ((π 0).symm x) + b i) ∧
    equivalent π ν.val ∧ order ν.val = order π ∧ R ν.val 1 = R π 1 ∧ S ν.val 1 = S π 1

/-- The two small cyclic orders characterize ordinary equivalence to the printed seeds. -/
@[expose] def PhysicalClasses : Prop :=
  ∀ π : Profile,
    (order π = 5 ↔ equivalent (fun _ => Equiv.refl F) π) ∧ (order π = 10 ↔ equivalent J π)

/-- Exact gap limit for J and a strict upper bound on the rest of the family. -/
@[expose] def RemainingDensity : Prop :=
  Tendsto (printedGap J) atTop (𝓝 (1 / 10 - 1 / 6635520)) ∧
  (1 / 40 : ℝ) < 1 / 10 - 1 / 6635520 ∧
  ∀ π : Profile, order π ≠ 10 → ∃ x : ℝ,
    Tendsto (printedGap π) atTop (𝓝 x) ∧ 0 ≤ x ∧ x ≤ 1 / 40

/-- A branch, a clock location, and a nonzero frequency. -/
abbrev Probe := Bool × F × {d : F // d ≠ 0}

/-- The two intercepts are 2 and 3. The original exceptional block is one. -/
@[expose] def address (x : Probe) : Mode :=
  let a : F := if x.1 then 2 else 3
  let j := x.2.1
  let d := x.2.2.val
  (a+j*d, j+1, 1, if j = 0 then J 1 (a+d) - J 1 a else d)

/-- The forty physical modes give a faithful permutation action of the full joint group. -/
@[expose] def FortyModes : Prop :=
  Nat.card Probe = 40 ∧ Function.Injective address ∧
  (∀ g ∈ actions J, ∃ σ : Perm Probe, ∀ x, g (address x) = address (σ x)) ∧
  (∀ f ∈ actions J, ∀ g ∈ actions J, (∀ x, f (address x) = g (address x)) → f = g) ∧
  Nat.card ↥(actions J) = 5 * 6 ^ 4 * 4 ^ 5 ∧ 5 * 6 ^ 4 * 4 ^ 5 = (6635520 : ℕ)

end

end Butson.Fifth.Public
end

namespace ButsonQuinticProfiles

/-- Reduction to normalized profiles preserving the two counts and the twist order. -/
theorem normalization : Butson.Fifth.Public.Normalization :=
  by sorry

/-- The full distribution of the two counts on normalized quintic profiles. -/
theorem distribution : Butson.Fifth.Public.Distribution :=
  by sorry

/-- Cycle decomposition of the single twist and fixed counts of its powers. -/
theorem cyclic_profile : Butson.Fifth.Public.CyclicProfile :=
  by sorry

/-- Single and joint power moments for the transposition, with arbitrary marks. -/
theorem power_moments : Butson.Fifth.Public.PowerMoments :=
  by sorry

/-- Faithfulness on forty specified modes and the joint group order. -/
theorem forty_modes : Butson.Fifth.Public.FortyModes :=
  by sorry

/-- Orders five and ten on normalized profiles and the permutations realizing them. -/
theorem order_cases : Butson.Fifth.Public.OrderCases :=
  by sorry

/-- The double affine orbit of one transposition. -/
theorem double_orbit : Butson.Fifth.Public.DoubleOrbit :=
  by sorry

/-- The row phases and column translation carrying the transposition to inversion. -/
theorem inversion_change : Butson.Fifth.Public.InversionChange :=
  by sorry

/-- Equivalence classes of the least two twist orders on arbitrary profiles. -/
theorem physical_classes : Butson.Fifth.Public.PhysicalClasses :=
  by sorry

/-- Limit at the transposition and the upper bound for the remaining profiles. -/
theorem remaining_density : Butson.Fifth.Public.RemainingDensity :=
  by sorry

/-- Product ranks with a Fourier factor and the sharp finite gap bound. -/
theorem fourier_partner : Butson.Fifth.Public.FourierPartner :=
  by sorry

end ButsonQuinticProfiles
