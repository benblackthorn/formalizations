module

public import ConductorDescent.Statements.NineteenCompanions
public import ConductorDescent.Statements.PowerCounts

/-!
# The last agreement counts at length nineteen

Seventh-power agreements within a row count ordered pairs, including the
diagonal. The total of corrected agreements omits the identity lag and
includes two extra ones at each of the other eighteen lags.
-/

public section

namespace ConductorDescent.Statements

open ConductorDescent.Boundary (rowBag)
open ConductorDescent.Interval renaming powerCount → countPower

namespace Order19

open scoped Classical

/-- Ordered seventh-power agreements over the whole square of sites. -/
@[expose]
noncomputable def agreements (A : Row) : ℕ :=
  (Finset.univ.filter fun p : Time × Time => A p.1 ^ 7 = A p.2 ^ 7).card

/-- The seventh-power agreements contributed by a corrected list. -/
@[expose]
noncomputable def correctedAgreements (A B : Row) (t : Time) : ℕ :=
  countPower 7 1 (rowBag (correctedList A B t))

/-- Total corrected seventh-power agreements over the eighteen nonidentity lags. -/
@[expose]
noncomputable def totalAgreements (A B : Row) : ℕ :=
  ∑ t ∈ Finset.univ.erase 1, correctedAgreements A B t

/-- All ratio labels modulo the 35th roots, including the corrections. -/
@[expose]
def ratioLabels (A B : Row) : Set ℂ :=
  {z | ∃ t : Time, ∃ w ∈ rowBag (correctedList A B t), w ^ 35 = z}

end Order19

open Order19

/-- The three coincident pentagons force at least thirteen fifth-power agreements
in each corrected list. A split into one pentagon and five heptagons allows at
most ten. The two rows supply at most nine ratio labels. -/
@[expose]
def RepeatedBlockBoundsAtNineteen : Prop :=
  (∀ k : ℕ, Odd k → 5 = k.minFac → ∀ X L, Decomposes k X L →
    (L.map Prod.fst).Perm [5,7,7,7,7,7] → countPower 5 1 X ≤ 10) ∧
  ∀ k : ℕ, Odd k → 5 = k.minFac → ∀ A B : Row,
    IsRow k A → IsRow k B → VanishingRow k A → ∀ S, DifferenceTriple S →
    ∀ a ∈ roots k, ThreePentagons S B a a a →
      15 ≤ countPower 5 (a ^ 5) (rowBag B) ∧
      (∀ t, 13 ≤ countPower 5 1 (rowBag (correctedList A B t))) ∧
      (cosets35 A).card ≤ 3 ∧ (cosets35 B).card ≤ 2 ∧ (ratioLabels A B).encard ≤ 9

/-- The rows give the lower bound before any use of the lag conditions.
Removing both diagonals and inserting the corrections leaves at least 162. -/
@[expose]
def AgreementFloorAtNineteen : Prop :=
  ∀ k : ℕ, Odd k → 5 = k.minFac → ∀ A B : Row,
    IsRow k A → IsRow k B → VanishingRow k A → ∀ S, DifferenceTriple S →
    ∀ a ∈ roots k, ThreePentagons S B a a a →
      2 * 49 + 5 ≤ agreements A ∧ 16 + 5 * 9 ≤ agreements B ∧
      totalAgreements A B + 2 = agreements A + agreements B ∧
      162 ≤ totalAgreements A B

/-- With the vanishing first row and three equal pentagons in the companion,
each nonidentity lag of a pair must split into eight pentagons. At most eight
seventh-power agreements per lag give at most 144 in total, short of 162. -/
@[expose]
def AgreementCeilingAtNineteen : Prop :=
  ∀ k : ℕ, Odd k → 5 = k.minFac → ∀ A B : Row, (A, B) ∈ legendrePairs k Time →
    VanishingRow k A → ∀ S, DifferenceTriple S → ∀ a ∈ roots k, ThreePentagons S B a a a →
      (∀ t : Time, t ≠ 1 → SplitsIntoCycles 8 5 (correctedList A B t) ∧
        (∀ L, Decomposes k (rowBag (correctedList A B t)) L →
          (L.map Prod.fst).Perm [5,5,5,5,5,5,5,5]) ∧
        correctedAgreements A B t ≤ 8) ∧
      totalAgreements A B ≤ 18 * 8 ∧ 162 ≤ totalAgreements A B

/-- No row of a pair with least prime divisor five can vanish at length nineteen. -/
@[expose]
def VanishingExclusionAtNineteen : Prop :=
  ∀ k : ℕ, Odd k → 5 = k.minFac → ∀ A B : Row, (A, B) ∈ legendrePairs k Time →
    rowSum A ≠ 0 ∧ rowSum B ≠ 0

end ConductorDescent.Statements
