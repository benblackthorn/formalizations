module

public import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# The primary range
-/

public section

namespace ConductorDescent

universe u

variable {G : Type u}

/-- The alphabet `μₖ` of complex `k`th roots of unity. -/
@[expose]
def roots (k : ℕ) : Set ℂ := {z | z ^ k = 1}

/-- A row over `μₖ` takes all its values in that alphabet. -/
@[expose]
def IsRow (k : ℕ) (W : G → ℂ) : Prop := ∀ x, W x ∈ roots k

/-- The sum of the entries of a row. -/
@[expose]
noncomputable def rowSum [Fintype G] (W : G → ℂ) : ℂ := ∑ x, W x

/-- Multiplication of all entries by one complex number. -/
@[expose]
def phase (a : ℂ) (W : G → ℂ) : G → ℂ := fun x => a * W x

/-- The autocorrelation at right lag `t`, conjugating the entry at `x * t`. -/
@[expose]
noncomputable def autocorrelation [Group G] [Fintype G] (W : G → ℂ) (t : G) : ℂ :=
  ∑ x, W x * star (W (x * t))

/-- The set `𝓛ₖ(G)` of ordered Legendre pairs over `μₖ`. -/
@[expose]
def legendrePairs (k : ℕ) (G : Type u) [Group G] [Fintype G] :
    Set ((G → ℂ) × (G → ℂ)) :=
  {w | IsRow k w.1 ∧ IsRow k w.2 ∧
    ∀ t : G, t ≠ 1 → autocorrelation w.1 t + autocorrelation w.2 t = -2}

end ConductorDescent

namespace ConductorDescent.Boundary

universe u

/-- The standard generator of `μₖ` for positive `k`. -/
@[expose]
noncomputable def root (k : ℕ) : ℂ := Complex.exp (((2 : ℕ) : ℂ) * Real.pi * Complex.I / (k : ℂ))

/-- The multiset of entries, retaining every repetition. -/
@[expose]
noncomputable def rowBag {I : Type u} [Fintype I] (A : I → ℂ) : Multiset ℂ :=
  Finset.univ.val.map A

/-- The `q`th roots translated by the multiplier `θ`. -/
@[expose]
noncomputable def cycleBag (q : ℕ) (θ : ℂ) : Multiset ℂ :=
  rowBag (fun i : Fin q => θ * root q ^ i.val)

end ConductorDescent.Boundary

namespace ConductorDescent

universe u

/-- Adjoin one occurrence of `1` to the row, at the new index `none`. -/
@[expose]
def completedRow {G : Type u} (W : G → ℂ) : Option G → ℂ :=
  fun x => x.elim 1 W

/-- Pool the two rows' products at right lag `t`, adjoining two occurrences of `1`. -/
@[expose]
def correctedList {G : Type u} [Group G] (A B : G → ℂ) (t : G) :
    Option G ⊕ Option G → ℂ :=
  Sum.elim (completedRow fun x => A x * star (A (x * t)))
    (completedRow fun x => B x * star (B (x * t)))

/-- The bound on completed length for descent to a prime power. -/
@[expose]
def InPrimaryRange (p H : ℕ) : Prop :=
  2 * (H : ℤ) * ((H : ℤ) - p) < (p : ℤ) ^ 3

end ConductorDescent

namespace ConductorDescent

open Boundary (rowBag cycleBag)

universe u

open scoped Classical

/-- The first coordinate is the length, the second is a root on the cycle. -/
abbrev CycleData := ℕ × ℂ

/-- A list of prime cycles covering the given multiset, with repetitions. -/
@[expose]
def Decomposes (k : ℕ) (X : Multiset ℂ) (L : List CycleData) : Prop :=
  (∀ c ∈ L, c.1.Prime ∧ c.1 ∣ k ∧ c.2 ∈ roots k) ∧ X = (L.map fun c => cycleBag c.1 c.2).sum

/-- Corrected lags are partitioned separately. The two added ones are included. -/
@[expose]
def LagLists {G : Type u} [Group G] [Fintype G] (k : ℕ) (A B : G → ℂ)
    (L : G → List CycleData) : Prop :=
  ∀ t : G, t ≠ 1 → Decomposes k (rowBag (correctedList A B t)) (L t)

end ConductorDescent

namespace ConductorDescent

open Boundary (rowBag cycleBag)

universe u v

open scoped Classical

/-- A block may be any nonempty part of one cycle. -/
@[expose]
def CycleBlock {G : Type u} (A : G → ℂ) (q : ℕ) (S : Finset G) : Prop :=
  S.Nonempty ∧ Set.InjOn A ↑S ∧ ∀ x ∈ S, ∀ y ∈ S, A x ^ q = A y ^ q

/-- A single orientation at a lag. -/
@[expose]
noncomputable def directedEdge {G : Type u} [Group G] (S T : Finset G) (t : G) : Finset G :=
  S.filter fun x => x * t ∈ T

end ConductorDescent

namespace ConductorDescent

open Boundary (rowBag cycleBag)

universe u

open scoped Classical

/-- The common numerical conditions in the larger range. -/
@[expose]
def LargeRange (k p n : ℕ) : Prop :=
  1 < k ∧ p = k.minFac ∧ 11 ≤ p ∧ 1 < n ∧ InPrimaryRange p (n + 1)

/-- Add a one for a negative sum, or put a one aside for a positive sum. -/
@[expose]
def SignedPacking {G : Type u} [Fintype G] (k : ℕ) (A : G → ℂ) (L : List CycleData) : Prop :=
  (rowSum A = -1 ∧ Decomposes k (rowBag (completedRow A)) L) ∨
  (rowSum A = 1 ∧ ∃ X, rowBag A = 1 ::ₘ X ∧ Decomposes k X L)

/-- Signed rows and lag splittings. The variable c is computed in the integers. -/
theorem range_slack :
  ∀ (G : Type u) [Group G] [Fintype G] (k p : ℕ), LargeRange k p (Fintype.card G) →
    ∀ A B : G → ℂ, (A, B) ∈ legendrePairs k G →
      let H := Fintype.card G + 1
      let b := H / p
      let d := H % p
      let c := (p : ℤ) - 2 * b * ((b : ℤ) - 1)
      p ≤ H ∧ 2 * H < p ^ 2 ∧ 1 ≤ c ∧ Odd c ∧
      2 * (2 * (b : ℤ) - 1) * d < c * p ∧
      (∃ α ∈ roots k, ∃ L, SignedPacking k (phase α A) L) ∧
      (∃ β ∈ roots k, ∃ L, SignedPacking k (phase β B) L) ∧
      (∃ L, LagLists k A B L) ∧
      ∀ L, LagLists k A B L → ∀ t, t ≠ 1 →
        Even (L t).length ∧ 2 ≤ (L t).length ∧ (L t).length ≤ 2 * b := by
  sorry

/-- Count both composite products and copies of one. -/
@[expose]
noncomputable def costly {G : Type u} [Group G] (A : G → ℂ) (S T : Finset G) (t : G) : ℕ :=
  ((directedEdge S T t).filter fun x => ¬ (orderOf (A x / A (x * t))).Prime).card

/-- Each costly product uses a cycle in addition to the two corrections.
The Further challenge states the numerical estimate as `capacity_bound`. -/
theorem crossing_capacity :
  ∀ (G : Type u) [Group G] [Fintype G] [DecidableEq G] (k p : ℕ),
    LargeRange k p (Fintype.card G) → ∀ A B : G → ℂ, IsRow k A → IsRow k B →
    ∀ L, LagLists k A B L → ∀ a b : ℕ, a.Prime → b.Prime → a ≠ b → a ∣ k → b ∣ k →
    ∀ S T : Finset G, Disjoint S T → CycleBlock A a S → CycleBlock A b T →
      let H := Fintype.card G + 1
      let m := H / p
      (∀ t, t ≠ 1 → costly A S T t + 2 ≤ (L t).length) ∧
      (∑ t ∈ Finset.univ.erase (1 : G), costly A S T t) ≤ (2 * m - 2) * (H - 2) := by
  sorry

/-- In the large-prime range with the required lag decompositions, every signed
packing of the row has a common cycle length. For negative sum this includes
the cycle through the added one. -/
theorem uniform_row_lengths :
  ∀ (G : Type u) [Group G] [Fintype G] (k p : ℕ), LargeRange k p (Fintype.card G) →
    ∀ A B : G → ℂ, IsRow k A → IsRow k B → ∀ L, LagLists k A B L →
    ∀ U, SignedPacking k A U → ∃ r : ℕ, r.Prime ∧ r ∣ k ∧ ∀ c ∈ U, c.1 = r := by
  sorry

end ConductorDescent

namespace ConductorDescent

universe u

/-- The row admits a signed packing with every cycle of prime length `r` dividing `k`. -/
@[expose]
def RowLength {G : Type u} [Fintype G] (k r : ℕ) (A : G → ℂ) : Prop :=
  r.Prime ∧ r ∣ k ∧ ∃ U, SignedPacking k A U ∧ ∀ c ∈ U, c.1 = r

/-- If the signs agree, two different lengths already violate the range
inequality. Without a sign condition the lag splittings force equality. -/
theorem common_length :
  ∀ (G : Type u) [Group G] [Fintype G] (k p : ℕ), LargeRange k p (Fintype.card G) →
    ∀ A B : G → ℂ, IsRow k A → IsRow k B →
    ∀ r s, RowLength k r A → RowLength k s B →
      (r ≠ s → rowSum A = -rowSum B) ∧ (∀ L, LagLists k A B L → r = s) := by
  sorry

/-- The norm obstruction after raising the letters to the power s. The
first assertion applies to a positive row even without a companion. -/
theorem positive_power_test :
  ∀ (G : Type u) [Group G] [Fintype G] (k p : ℕ), LargeRange k p (Fintype.card G) →
    ∀ s : ℕ, s.Prime → s ∣ k →
    ∀ A : G → ℂ, IsRow k A → rowSum A = 1 → ∀ U, SignedPacking k A U →
    (∀ c ∈ U, c.1 = s) →
      let W := (U.map fun c => c.2 ^ s).sum
      0 < U.length ∧ U.length < p ∧ W ≠ 0 ∧
      rowSum (fun i => A i ^ s) = 1 + s * W ∧
      ∀ B : G → ℂ, IsRow k B → ∀ L, LagLists k A B L →
        ∃ t, t ≠ 1 ∧ ∃ c ∈ L t, c.1 = s := by
  sorry

/-- In `LargeRange`, suppose the rows have a common cycle length and the corrected lag lists
split into cycles. Then both row sums are −1 and every lag cycle has the common length. -/
theorem common_signs :
  ∀ (G : Type u) [Group G] [Fintype G] (k p : ℕ), LargeRange k p (Fintype.card G) →
    ∀ A B : G → ℂ, IsRow k A → IsRow k B →
    ∀ r, RowLength k r A → RowLength k r B → ∀ L, LagLists k A B L →
      rowSum A = -1 ∧ rowSum B = -1 ∧
      ∀ t, t ≠ 1 → ∀ c ∈ L t, c.1 = r := by
  sorry

end ConductorDescent
