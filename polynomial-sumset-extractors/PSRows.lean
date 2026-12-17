module

public import PolynomialSums

/-! Counting relations by adjoining rows to a span of products over the dual numbers. -/

public section
noncomputable section
open Classical
namespace PolynomialSums

variable {m l : ℕ}

/-- A row of length l over the binary dual numbers, with its two components grouped. -/
abbrev DualRow (l : ℕ) := V l × V l

/-- Coordinatewise multiplication with the square of the second basis element equal to zero. -/
@[expose] def dualMul (r s : DualRow l) : DualRow l :=
  (r.1 * s.1, r.1 * s.2 + r.2 * s.1)

/-- The product of the initial rows indexed by t, including the empty product. -/
@[expose] def productRow (j : ℕ) (X Z : Fin l → V m) (t : Term m j) : DualRow l :=
  (fun i => values j (X i) t, fun i => tangent j (X i) (Z i) t)

/-- Rows orthogonal to P for the second component of the dual number dot product. -/
@[expose] def orthogonalRows (P : Submodule F (DualRow l)) : Set (DualRow l) :=
  {r | ∀ s ∈ P, dotProduct r.1 s.2 + dotProduct r.2 s.1 = 0}

/-- For d ≥ 2, enlarge P by products of the new row r with at most d − 1 distinct
initial rows. Products involving two later rows are unnecessary. -/
@[expose] def adjoinRow (d : ℕ) (X Z : Fin l → V m) (P : Submodule F (DualRow l))
    (r : DualRow l) : Submodule F (DualRow l) :=
  P ⊔ Submodule.span F (Set.range fun t => dualMul r (productRow (d - 1) X Z t))

/-- Columns whose tangent vector lies in neither W nor its translate by the value vector. -/
@[expose] def exceptionalColumns {j : ℕ} (X Z : Fin l → V m)
    (W : Submodule F (Coeff m j)) : Finset (Fin l) :=
  Finset.univ.filter fun i =>
    tangent j (X i) (Z i) ∉ W ∧ tangent j (X i) (Z i) + values j (X i) ∉ W

/-- For d ≥ 2, the least number of exceptional columns at degree d − 1 over spaces
of dimension at most 4q. The zero space is always a candidate. -/
@[expose] def exceptionCount (d q : ℕ) (X Z : Fin l → V m) : ℕ :=
  sInf {n : ℕ | ∃ W : Submodule F (Coeff m (d - 1)),
    Module.finrank F W ≤ 4 * q ∧ (exceptionalColumns X Z W).card = n}

/-- For d ≥ 2 and P projecting onto all first components, count the orthogonal rows
and those among them that increase the dimension by at most 4q. -/
@[expose] def OneRowBound (d : ℕ) : Prop :=
  ∀ {m l : ℕ} (q : ℕ) (X Z : Fin l → V m) (P : Submodule F (DualRow l)),
    (∀ x : V l, ∃ z : V l, (x, z) ∈ P) →
    Nat.card (orthogonalRows P) ≤ 2 ^ l ∧
    Nat.card {r : DualRow l // r ∈ orthogonalRows P ∧
      Module.finrank F (adjoinRow d X Z P r) ≤ Module.finrank F P + 4 * q} *
      2 ^ (exceptionCount d q X Z / 16) ≤ 2 ^ (l + 4 * q + 3)

/-- For fixed d ≥ 2 and sufficiently large k, count pairs of initial arrays with
admissible first array and exactly E exceptions at the minimum. -/
@[expose] def InitialPairBound (d : ℕ) : Prop :=
  ∃ K : ℕ, ∀ a k q : ℕ, K ≤ k → k ≤ a → a ≤ k ^ d → 1 ≤ q → q ≤ k ^ (d - 1) →
    let l := a * q
    let m := a / 100
    ∀ E : ℕ, Nat.card {p : (Fin l → V m) × (Fin l → V m) //
      Admissible d k q p.1 ∧ exceptionCount d q p.1 p.2 = E} ≤
      2 ^ (m * l + m * E + k * l / 20 + 16 * l)

/-- For d ≥ 2, the initial and single-row bounds imply the count of full relations
for each choice and ordering of the initial coordinates. -/
@[expose] def RowGrowth (d : ℕ) : Prop :=
  InitialPairBound d → OneRowBound d → RelationCount d

end PolynomialSums
