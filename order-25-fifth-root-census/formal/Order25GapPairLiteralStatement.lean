module

public import Order25FifthCensusStatement
public import Order25FifthCharacter
public import Mathlib.Data.Fintype.Prod
public import Mathlib.LinearAlgebra.Span.Defs
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.SetTheory.Cardinal.Finite

/-! Define the defect difference, its maximizers outside the Fourier spectrum and their
equivalence relations. -/

public section

noncomputable section
namespace LegendrePairs.Order25.FifthCensus.GapData
/-- A row or column label in the plane over the field of five elements. -/
abbrev Site := Axis
/-- An order-25 table of exponents modulo five. -/
abbrev EMatrix := Site → Site → F
/-- A phase offset for each pair of row cycle and column fibre. -/
abbrev PhaseTable := Site → F
/-- Evaluate the exponent table at the primary fifth root of unity. -/
@[expose]
def entries (A : EMatrix) : Square := fun i j => phase (A i j)
/-- Interchange row and column labels in an exponent table. -/
@[expose]
def transposed (A : EMatrix) : EMatrix := fun i j => A j i
/-- Evaluation at the primary root gives a fifth-root Hadamard matrix. -/
@[expose]
def isButson (A : EMatrix) : Prop := butson (entries A)
/-- A nonconstant coordinate multiplier preserves the set of projective rows. -/
@[expose]
def hasRowTranslation (A : EMatrix) : Prop := translates (entries A)
/-- A nonconstant coordinate multiplier preserves the set of projective columns. -/
@[expose]
def hasColumnTranslation (A : EMatrix) : Prop := translates (turn (entries A))
/-- The two evaluations differ by row and column permutations and unit rephasings. -/
@[expose]
def ordinaryEquiv (A B : EMatrix) : Prop :=
  LegendrePairs.Order25.FifthCensus.ordinary (entries A) (entries B)

/-- A matrix entry indexed by a row site and a column site. -/
abbrev Grid := Site × Site
/-- The three coefficients of u²v²(A + Bv + Cu) in profile 00001. -/
abbrev Params := F × F × F
/-- Angular velocities over K, with one coordinate per entry. -/
abbrev Motion (K : Type) := Site → Site → K

/-- The angular Berezin matrix scaled by 1/25, with rectangle exponents multiplied by w. -/
@[expose] def angular (A : EMatrix) (w : Fˣ) : Matrix Grid Grid ℂ :=
  Matrix.of fun x y => (25 : ℂ)⁻¹ * phase
    ((w : F) * (A x.1 y.2 + A y.1 x.2 - A x.1 x.2 - A y.1 y.2))

/-- The polynomial (z−1)²⁵(z⁵−1)¹²⁰ of the Fourier matrix on the plane. -/
@[expose] def fourier : Polynomial ℂ :=
  (Polynomial.X - 1) ^ 25 * (Polynomial.X ^ 5 - 1) ^ 120

/-- Census tables outside the Fourier spectrum at the primary embedding. -/
@[expose] def domain (A : EMatrix) : Prop :=
  isButson A ∧ (hasRowTranslation A ∨ hasColumnTranslation A) ∧
    (angular A 1).charpoly ≠ fourier

/-- The first variation of the ordered row inner product with the common factor i removed. -/
@[expose] def residual {K : Type} [Field K] [Algebra K ℂ]
    (A : EMatrix) (V : Motion K) (i r : Site) : ℂ :=
  ∑ j : Site, phase (A i j - A r j) * algebraMap K ℂ (V i j - V r j)

/-- Angular solutions over K that vanish on row c and column c. -/
@[expose] def velocities (K : Type) [Field K] [Algebra K ℂ]
    (A : EMatrix) (c : Site) : Set (Motion K) :=
  {V | (∀ i r : Site, i ≠ r → residual A V i r = 0) ∧
    (∀ j : Site, V c j = 0) ∧ (∀ i : Site, V i c = 0)}

/-- Dimension of the angular solutions over K after dephasing at the origin. -/
@[expose] def defect (K : Type) [Field K] [Algebra K ℂ] (A : EMatrix) : ℕ :=
  Module.finrank K (Submodule.span K (velocities K A (0, 0)))

/-- Real defect minus rational defect, computed in the integers. -/
@[expose] def signed (A : EMatrix) : ℤ :=
  (defect ℝ A : ℤ) - (defect ℚ A : ℤ)

/-- The defect differences attained outside the primary Fourier spectrum. -/
@[expose] def values : Set ℤ :=
  {g | ∃ A : EMatrix, domain A ∧ signed A = g}

/-- The fibre permutation swaps 3 and 4 at k = 4 and fixes all labels elsewhere. -/
@[expose] def specialLabel (s k : F) : F :=
  if k = 4 then (if s = 3 then 4 else if s = 4 then 3 else s) else s

/-- The exponent ak + πₖ(s)t + D(s,k) for the profile with a single exceptional fibre. -/
@[expose] def chart (D : PhaseTable) : EMatrix := fun i j =>
  i.2 * j.1 + specialLabel i.1 j.1 * j.2 + D (i.1, j.1)

/-- The gap-48 example with cubic phase offsets in fibres 2 and 3. -/
@[expose] def witness : EMatrix :=
  chart (fun p => if p.2 = 2 then p.1 - p.1 ^ 3 else
    if p.2 = 3 then 2 * p.1 ^ 3 + 2 * p.1 ^ 2 + p.1 else 0)

/-- The zero-phase matrix of the same exceptional profile as the gap-48 example. -/
@[expose] def mate : EMatrix := chart 0

/-- The exceptional profile with phase u²v²(A + Bv + Cu) centered at (1,4). -/
@[expose] def shifted (z : Params) : EMatrix :=
  chart (fun p =>
    let u := p.1 - 1
    let v := p.2 - 4
    z.1 * u ^ 2 * v ^ 2 + z.2.1 * u ^ 2 * v ^ 3 + z.2.2 * u ^ 3 * v ^ 2)

/-- Up to ordinary equivalence and transpose, the phase has a nonzero centered triple. -/
@[expose] def locus (A : EMatrix) : Prop :=
  ∃ z : Params, z ≠ (0, 0, 0) ∧
    (ordinaryEquiv A (shifted z) ∨ ordinaryEquiv (transposed A) (shifted z))

/-- A census table outside the Fourier spectrum with defect difference 48. -/
abbrev Attainer := {A : EMatrix // domain A ∧ signed A = 48}

/-- Ordinary monomial equivalence restricted to the tables attaining 48. -/
@[expose] def ordinary (A B : Attainer) : Prop := ordinaryEquiv A.val B.val

/-- Equivalence of gap-48 tables allowing transpose as well as monomial operations. -/
@[expose] def extended (A B : Attainer) : Prop :=
  ordinary A B ∨ ordinaryEquiv (transposed A.val) B.val

/-- The sharp gap outside the Fourier spectrum, its equality classes and the isospectral pair. -/
@[expose] def offFourierGap : Prop :=
  IsGreatest values 48 ∧ domain witness ∧ domain mate ∧
  signed witness = 48 ∧ defect ℝ witness = 64 ∧ defect ℝ mate = 64 ∧
  defect ℚ witness = 16 ∧ defect ℚ mate = 40 ∧
  (∀ w : Fˣ, (angular witness w).charpoly = (angular mate w).charpoly) ∧
  (∀ A : EMatrix, domain A → (signed A = 48 ↔ locus A)) ∧
  Nat.card (Quot ordinary) = 26 ∧ Nat.card (Quot extended) = 13

end LegendrePairs.Order25.FifthCensus.GapData
end
