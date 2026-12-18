module

public import ConductorDescent.Statements.RangeCounts

/-!
# Lengths on the two rows and the signs of their sums
-/

public section

namespace ConductorDescent

universe u

/-- The row admits a signed packing with every cycle of prime length `r` dividing `k`. -/
@[expose]
def RowLength {G : Type u} [Fintype G] (k r : ℕ) (A : G → ℂ) : Prop :=
  r.Prime ∧ r ∣ k ∧ ∃ U, SignedPacking k A U ∧ ∀ c ∈ U, c.1 = r

/-- If the signs agree, two different lengths already violate the range
inequality. Without a sign condition the lag splittings force equality. -/
@[expose]
def CommonLength : Prop :=
  ∀ (G : Type u) [Group G] [Fintype G] (k p : ℕ), LargeRange k p (Fintype.card G) →
    ∀ A B : G → ℂ, IsRow k A → IsRow k B →
    ∀ r s, RowLength k r A → RowLength k s B →
      (r ≠ s → rowSum A = -rowSum B) ∧ (∀ L, LagLists k A B L → r = s)

/-- The norm obstruction after raising the letters to the power s. The
first assertion applies to a positive row even without a companion. -/
@[expose]
def PositivePowerTest : Prop :=
  ∀ (G : Type u) [Group G] [Fintype G] (k p : ℕ), LargeRange k p (Fintype.card G) →
    ∀ s : ℕ, s.Prime → s ∣ k →
    ∀ A : G → ℂ, IsRow k A → rowSum A = 1 → ∀ U, SignedPacking k A U →
    (∀ c ∈ U, c.1 = s) →
      let W := (U.map fun c => c.2 ^ s).sum
      0 < U.length ∧ U.length < p ∧ W ≠ 0 ∧
      rowSum (fun i => A i ^ s) = 1 + s * W ∧
      ∀ B : G → ℂ, IsRow k B → ∀ L, LagLists k A B L →
        ∃ t, t ≠ 1 ∧ ∃ c ∈ L t, c.1 = s

/-- In `LargeRange`, suppose the rows have a common cycle length and the corrected lag lists
split into cycles. Then both row sums are −1 and every lag cycle has the common length. -/
@[expose]
def CommonSigns : Prop :=
  ∀ (G : Type u) [Group G] [Fintype G] (k p : ℕ), LargeRange k p (Fintype.card G) →
    ∀ A B : G → ℂ, IsRow k A → IsRow k B →
    ∀ r, RowLength k r A → RowLength k r B → ∀ L, LagLists k A B L →
      rowSum A = -1 ∧ rowSum B = -1 ∧
      ∀ t, t ≠ 1 → ∀ c ∈ L t, c.1 = r

end ConductorDescent
