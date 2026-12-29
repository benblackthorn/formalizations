module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.RingTheory.Finiteness.Defs
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.LinearAlgebra.Dual.Defs
public import Mathlib.LinearAlgebra.Span.Defs
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.Order.Setoid.Basic
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Data.Finset.BooleanAlgebra
public import Mathlib.LinearAlgebra.Dimension.Free
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Topology.Algebra.Projectivization
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import Mathlib.Algebra.Homology.ShortComplex.Abelian
public import Mathlib.Algebra.Homology.EulerCharacteristic
public import Mathlib.Algebra.Module.ULift
public import Mathlib.AlgebraicTopology.SingularHomology.Basic

/-!
# Reciprocal Fourier fibres and labelled circuits

Theorems 2.1 and 4.1 of *Finite reciprocal Fourier fibres and the cyclic 14- and
22-root schemes*. Finiteness concerns classes of complex points. Length means
dimension of the coordinate algebra and therefore retains multiplicity.
-/

public section

namespace ReciprocalArrangements.BoundaryFibre

variable {I K : Type} [Fintype I] [Fintype K]

/-- The finite Fourier table will be bound on the original labels. No
orthogonality, distinctness, or weight restrictions enter these definitions. -/
noncomputable abbrev read (A : K → I → ℂ) (x : I → ℂ) (k : K) : ℂ :=
  ∑ i : I, A k i * x i

/-- Pointwise reciprocal of the input vector. -/
noncomputable abbrev inverse (x : I → ℂ) (i : I) : ℂ := (x i)⁻¹

/-- Products of the two transforms on a vector and its reciprocal. -/
noncomputable abbrev profile (A B : K → I → ℂ) (x : I → ℂ) (k : K) : ℂ :=
  read A x k * read B (inverse x) k

/-- Nonzero coordinates and the prescribed transform products. -/
@[expose] def torus (A B : K → I → ℂ) (w : K → ℂ) (x : I → ℂ) : Prop :=
  (∀ i : I, x i ≠ 0) ∧ ∀ k : K, profile A B x k = w k

/-- Torus solutions with coordinate one at the chosen origin. -/
@[expose] def fibre (A B : K → I → ℂ) (w : K → ℂ) (o : I) : Set (I → ℂ) :=
  {x | x o = 1 ∧ torus A B w x}

open MvPolynomial

/-- One equation for the chosen chart, both time lists, and every
frequency. We retain every frequency equation. -/
noncomputable abbrev equations (A B : K → I → ℂ) (w : K → ℂ) (o : I) :
    Option (I ⊕ K) → MvPolynomial (I ⊕ I) ℂ
  | none => X (.inl o) - 1
  | some (.inl i) => X (.inl i) * X (.inr i) - 1
  | some (.inr k) =>
      (∑ i : I, C (A k i) * X (.inl i)) * (∑ i : I, C (B k i) * X (.inr i)) - C (w k)

/-- Coordinate algebra of the normalized reciprocal equations. -/
abbrev scheme (A B : K → I → ℂ) (w : K → ℂ) (o : I) :=
  MvPolynomial (I ⊕ I) ℂ ⧸ Ideal.span (Set.range (equations A B w o))

/-- Finite complex dimension of the algebra and finiteness of its point set. -/
@[expose] def finiteFibre (A B : K → I → ℂ) (w : K → ℂ) (o : I) : Prop :=
  Module.Finite ℂ (scheme A B w o) ∧ (fibre A B w o).Finite

end ReciprocalArrangements.BoundaryFibre

namespace ReciprocalArrangements.Physical.Displayed

open Module BoundaryFibre

variable (G : Type) [AddCommGroup G] [Fintype G] [DecidableEq G]
  [DecidableEq (AddChar G ℂ)]

/-- Ideal off-peak condition, with a positive shift. -/
abbrev idealOffPeak (x : G → ℂ) : Prop :=
  ∀ h : G, h ≠ 0 → ∑ g, x (g + h) / x g = -1

/-- Dephasing by the original time label 0: no shift, conjugation,
frequency permutation or other identification is imposed. -/
noncomputable abbrev phaseRelation :=
  Setoid.ker (fun x : {v : G → ℂ // (∀ g, ‖v g‖ = 1) ∧ idealOffPeak G v} =>
    fun g => x.val g / x.val 0)

/-- Equality of off-peak solutions after division by their value at zero. -/
noncomputable abbrev scalarRelation :=
  Setoid.ker (fun x : {v : G → ℂ // (∀ g, v g ≠ 0) ∧ idealOffPeak G v} =>
    fun g => x.val g / x.val 0)

/-- Signed projective beta by inclusion-exclusion on the labelled
coordinate and Fourier hyperplanes. -/
noncomputable abbrev signedBeta : ℤ :=
  let n := Fintype.card G
  let T : G → Dual ℂ (G → ℂ) := fun g => LinearMap.proj g
  let F : AddChar G ℂ → Dual ℂ (G → ℂ) := fun χ => ∑ g, χ g • T g
  let L := Sum.elim T F
  (-1 : ℤ) ^ (n - 1) *
    ∑ J : Finset (G ⊕ AddChar G ℂ), (-1 : ℤ) ^ J.card *
      ((n : ℤ) - finrank ℂ (Submodule.span ℂ (L '' (↑J : Set (G ⊕ AddChar G ℂ)))))

/-- Target power one at the trivial character and group order plus one elsewhere. -/
noncomputable abbrev idealPowers (χ : AddChar G ℂ) : ℂ :=
  if χ = 0 then 1 else (Fintype.card G : ℂ) + 1

/-- Target powers for constant off-peak value minus r. -/
noncomputable abbrev negativePowers (r : ℝ) (χ : AddChar G ℂ) : ℂ :=
  let n : ℂ := Fintype.card G
  if χ = 0 then n - (n - 1) * (r : ℂ) else n + (r : ℂ)

/-- The rectangular quotient retains both time lists and all
character equations. It does not take the radical. -/
abbrev idealScheme :=
  scheme (fun (χ : AddChar G ℂ) g => χ g) (fun χ g => χ (-g)) (idealPowers G) 0

/-- Theorem 2.1, with the zero-principal endpoint included. -/
abbrev claim : Prop :=
  _root_.Finite (Quotient (phaseRelation G)) ∧
  _root_.Finite (Quotient (scalarRelation G)) ∧
  (1 < Fintype.card G →
    Module.Finite ℂ (idealScheme G) ∧
    (finrank ℂ (idealScheme G) : ℤ) = signedBeta G ∧
    signedBeta G ≤ (Nat.choose (2 * Fintype.card G - 2) (Fintype.card G - 1) : ℤ)) ∧
  (IsAddCyclic G → (Fintype.card G).Prime →
    signedBeta G = (Nat.choose (2 * Fintype.card G - 2) (Fintype.card G - 1) : ℤ)) ∧
  ∀ r : ℝ, (0 < r ∧ ((Fintype.card G : ℝ) - 1) * r ≤ Fintype.card G) →
    finiteFibre (fun (χ : AddChar G ℂ) g => χ g) (fun χ g => χ (-g)) (negativePowers G r) 0

end ReciprocalArrangements.Physical.Displayed

namespace ReciprocalArrangements.Display41

open Module

variable {I E : Type*} [Fintype I] [DecidableEq I] [NormedAddCommGroup E]
  [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  (L : I → Dual ℂ E) (w : I → ℂ)

/-- Complex span of the labelled forms in the subset. -/
noncomputable abbrev spanRows (J : Finset I) :=
  Submodule.span ℂ (L '' (↑J : Set I))

/-- Nonempty, flat, proper, balanced and connected, with no quotient on the labels. -/
abbrev balancedFlat (J : Finset I) : Prop :=
  J.Nonempty ∧ (∀ i, L i ∈ spanRows L J → i ∈ J) ∧
  finrank ℂ (spanRows L J) < finrank ℂ E ∧ (∑ i ∈ J, w i) = 0 ∧
  ∀ K : Finset I, K ⊆ J → K.Nonempty →
    Disjoint (spanRows L K) (spanRows L (J \ K)) → K = J

/-- A minimally dependent row set spanning a hyperplane in the dual space. -/
abbrev circuit (R : Finset I) : Prop :=
  finrank ℂ (spanRows L R) + 1 = finrank ℂ E ∧
  (∀ a ∈ R, LinearIndependent ℂ (fun i : ↥(R.erase a) => L i.val)) ∧
  ∃ c : I → ℂ, (∃ i ∈ R, c i ≠ 0) ∧ (∀ x, ∑ i ∈ R, c i * L i x = 0)

/-- The witness uses one dependence in both the relation and the equations for v. -/
abbrev nonzeroNormal (R : Finset I) : Prop :=
  ∃ (c : I → ℂ) (u v : E), (∃ i ∈ R, c i ≠ 0) ∧
    (∀ x, ∑ i ∈ R, c i * L i x = 0) ∧ u ≠ 0 ∧ (∀ i ∈ R, L i u = 0) ∧
    (∀ i ∈ R, L i v = w i / c i) ∧ (∑ j ∈ Rᶜ, w j * (L j v / L j u)) ≠ 0

/-- Coordinate indices for the kernel of the chosen form. -/
abbrev axes (j : I) := Fin (finrank ℂ (LinearMap.ker (L j)))

/-- Kernel coordinate slots and one inverse slot for each form. -/
abbrev slots (j : I) := axes L j ⊕ I

/-- Basis vector of the kernel viewed in the ambient space. -/
noncomputable abbrev direction (j : I) (k : axes L j) : E :=
  (finBasis ℂ (LinearMap.ker (L j)) k : E)

/-- On L_j = 1 choose an origin o. The left slots are the tangent coordinates at o;
the right slots are the reciprocals of all original forms, including the gauge. -/
noncomputable abbrev equations (j : I) (o : E) : slots L j → MvPolynomial (slots L j) ℂ :=
  let x : slots L j → MvPolynomial (slots L j) ℂ := MvPolynomial.X
  Sum.elim
    (fun k => ∑ i, (w i * L i (direction L j k)) • x (Sum.inr i))
    (fun i =>
      (algebraMap ℂ (MvPolynomial (slots L j) ℂ) (L i o) +
        ∑ k : axes L j, L i (direction L j k) • x (Sum.inl k)) *
        x (Sum.inr i) - 1)

/-- The quotient is not replaced by its reduced algebra. -/
abbrev ringOf {J : Type*} (F : J → MvPolynomial J ℂ) :=
  MvPolynomial J ℂ ⧸ Ideal.span (Set.range F)

/-- The polynomial quotient is finite with the indicated complex dimension. -/
abbrev lengthIs {J : Type*} (F : J → MvPolynomial J ℂ) (m : ℤ) : Prop :=
  Module.Finite ℂ (ringOf F) ∧ (finrank ℂ (ringOf F) : ℤ) = m

/-- Common finite length in all normalized patches, including the zero-dimensional case. -/
abbrev criticalLength (m : ℤ) : Prop :=
  ((∃ (j : I) (o : E), L j o = 1) ∨ (finrank ℂ E = 0 ∧ m = 0)) ∧
    ∀ (j : I) (o : E), L j o = 1 → lengthIs (equations L w j o) m

end ReciprocalArrangements.Display41

namespace ReciprocalArrangements.Display41.Ordinary

section
open Module CategoryTheory CategoryTheory.Limits AlgebraicTopology
open scoped Classical

universe u

/-- The rational coefficient object in the universe of the space. -/
noncomputable abbrev coeffQ : ModuleCat.{u} ℚ := ModuleCat.of ℚ (ULift.{u} ℚ)

/-- Rational singular homology functor in the given degree. -/
noncomputable abbrev rational (q : ℕ) : TopCat.{u} ⥤ ModuleCat.{u} ℚ :=
  (singularHomologyFunctor.{u} (ModuleCat.{u} ℚ) q).obj coeffQ.{u}

variable (X : Type u) [TopologicalSpace X]

/-- Rational homology group of the space at the given degree. -/
noncomputable abbrev groupQ (q : ℕ) : ModuleCat.{u} ℚ :=
  (rational.{u} q).obj (TopCat.of X)

/-- Enforced on every space whose ordinary characteristic is used. -/
abbrev Tame : Prop :=
  (∀ q, FiniteDimensional ℚ (groupQ X q)) ∧
  ∃ m : ℕ, ∀ q, m ≤ q → Subsingleton (groupQ X q)

/-- Unreduced rational singular homology, not a cell-count definition. -/
noncomputable abbrev ordChi : ℤ :=
  GradedObject.eulerChar (ComplexShape.down ℕ) (groupQ X)

end

open Module
open scoped Classical

open scoped LinearAlgebra.Projectivization

variable {I E : Type*} [Fintype I] [DecidableEq I] [NormedAddCommGroup E]
  [NormedSpace ℂ E] [FiniteDimensional ℂ E] (L : I → Dual ℂ E) (j : I)

/-- The projective complement of these actual hyperplanes. -/
abbrev complement : Set (ℙ ℂ E) := {p | ∀ i, L i p.rep ≠ 0}

end ReciprocalArrangements.Display41.Ordinary

namespace ReciprocalArrangements.Display41.Ordinary
open Module
open scoped Classical

variable {I E : Type*} [Fintype I] [DecidableEq I] [NormedAddCommGroup E]
  [NormedSpace ℂ E] [FiniteDimensional ℂ E] (L : I → Dual ℂ E) (w : I → ℂ)

/-- The labelled ordinary Euler-loss statement. -/
@[expose] def ordinaryClaim : Prop :=
  spanRows L Finset.univ = ⊤ →
  Function.Injective (fun i => LinearMap.ker (L i)) →
  (∀ i, L i ≠ 0) →
  (∀ i, w i ≠ 0) →
  (∑ i, w i) = 0 →
  (∀ R, balancedFlat L w R → circuit L R) →
  (∀ R, balancedFlat L w R → nonzeroNormal L w R) →
  Tame (complement L) ∧
  criticalLength L w ((-1 : ℤ) ^ (finrank ℂ E - 1) * ordChi (complement L) -
    (Nat.card {R : Finset I // balancedFlat L w R} : ℤ))

end ReciprocalArrangements.Display41.Ordinary

namespace ReciprocalArrangements
open Module

/-- Theorem 2.1. Ideal rows form finitely many phase classes, and reciprocal
solutions form finitely many scalar classes. At group size above one, the ideal
length equals the beta invariant. Prime cyclic groups attain the binomial bound.
The negative correlation −r requires r > 0 and (n−1)r ≤ n. Equality gives
zero principal power. -/
theorem finiteFourierProfiles (G : Type) [AddCommGroup G] [Fintype G]
    [d : DecidableEq (AddChar G ℂ)] : Physical.Displayed.claim G :=
  by sorry

/-- Theorem 4.1. Take a finite spanning family of nonzero complex linear
forms with distinct kernels and nonzero weights of total zero. Suppose every
nonempty proper balanced connected flat is a corank-one circuit with nonzero
normal term. The critical length equals the signed ordinary Euler characteristic
of the projective complement minus the number of these labelled flats. -/
theorem circuitLength {I E : Type*} [Fintype I] [DecidableEq I] [NormedAddCommGroup E]
    [NormedSpace ℂ E] [FiniteDimensional ℂ E] (L : I → Dual ℂ E) (w : I → ℂ) :
    Display41.Ordinary.ordinaryClaim L w :=
  by sorry

end ReciprocalArrangements
