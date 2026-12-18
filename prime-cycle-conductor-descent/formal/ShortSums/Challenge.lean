module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.Solvable
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
public import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Vanishing lists, the row sums and two cycles

The support of a list counts distinct letters. Its length counts all occurrences.
Lam and Leung's theorem enters the short-list ranges. The odd-order theorem of
Feit and Thompson enters two-cycle descent. Both are explicit hypotheses.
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

/-- The phase `a` in the original alphabet gives sum `-1`, and no other such phase does. -/
@[expose]
def IsUniqueNormalizingPhase [Fintype G] (k : ℕ) (W : G → ℂ) (a : ℂ) : Prop :=
  a ∈ roots k ∧ rowSum (phase a W) = -1 ∧
    ∀ b ∈ roots k, rowSum (phase b W) = -1 → b = a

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

/-- The subset `𝓝ₖ(G)` in which both rows have sum `-1`. -/
@[expose]
def normalizedPairs (k : ℕ) (G : Type u) [Group G] [Fintype G] :
    Set ((G → ℂ) × (G → ℂ)) :=
  {w | w ∈ legendrePairs k G ∧ rowSum w.1 = -1 ∧ rowSum w.2 = -1}

/-- The odd-order theorem of Feit and Thompson specialized to the given finite group. -/
@[expose]
def FeitThompson (G : Type u) [Group G] [Fintype G] : Prop :=
  Odd (Fintype.card G) → Group.IsSolvable G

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

/-- A partition into `h` cycles of length `r` uses each occurrence exactly once.
Each cycle has its own phase of modulus one and one copy of each rotated root. -/
@[expose]
def SplitsIntoCycles {ι : Type u} (h r : ℕ) (W : ι → ℂ) : Prop :=
  ∃ c : Fin h → ℂ, (∀ i, ‖c i‖ = 1) ∧
    ∃ e : (Fin h × ↥(roots r)) ≃ ι, ∀ i z, W (e (i, z)) = c i * (z : ℂ)

/-- The least prime divisor of `k` strictly above `p`. -/
@[expose]
def NextFactor (k p q : ℕ) : Prop :=
  q.Prime ∧ q ∣ k ∧ p < q ∧ ∀ r : ℕ, r.Prime → r ∣ k → p < r → q ≤ r

/-- The list is the multiset sum of translated cycles with prime lengths dividing `k`. -/
@[expose]
def PrimePartition (k : ℕ) (X : Multiset ℂ) : Prop :=
  ∃ b : ℕ, ∃ r : Fin b → ℕ, ∃ c ω : Fin b → ℂ,
    (∀ i, (r i).Prime ∧ r i ∣ k ∧ c i ∈ roots k ∧ IsPrimitiveRoot (ω i) (r i)) ∧
    X = ∑ i : Fin b, (Finset.univ : Finset (Fin (r i))).val.map
      (fun j => c i * ω i ^ j.val)

/-- The vanishing-sum result of Lam and Leung at the given alphabet, with `p`
its least prime divisor. With fewer than three primes the support test is empty. -/
@[expose]
def LamLeung (k p : ℕ) : Prop :=
  ∀ X : Multiset ℂ, (∀ z ∈ X, z ∈ roots k) → X.sum = 0 →
    (∀ q v : ℕ, NextFactor k p q → NextFactor k q v →
      X.toFinset.card < p * (q - 1) + v - q) → PrimePartition k X

/-- Average powers over units modulo `k`. For a `k`th root this gives its normalized trace. -/
@[expose]
noncomputable def normalizedTrace (k : ℕ) [NeZero k] (z : ℂ) : ℂ :=
  (∑ a : (ZMod k)ˣ, z ^ (a : ZMod k).val) / (Nat.totient k : ℂ)

/-- There is one phase, in the original alphabet, making the row sum a sign. -/
@[expose]
def UniqueSign {G : Type u} [Fintype G] (k : ℕ) (W : G → ℂ) : Prop :=
  ∃! a : ℂ, a ∈ roots k ∧ (rowSum (phase a W) = 1 ∨ rowSum (phase a W) = -1)

/-- The self-overlap at right lag `t` of the sites outside the base coset. -/
@[expose]
noncomputable def outsideOverlap {G : Type u} [Group G] [Fintype G]
    (r : ℕ) (W : G → ℂ) (t : G) : ℕ :=
  (Finset.univ.filter fun x => W x ^ r ≠ 1 ∧ W (x * t) ^ r ≠ 1).card

/-- Crossing products from a full cycle to the other block. At site `u j`
the cycle contributes the `j`th power of the chosen root. -/
@[expose]
noncomputable def cycleCrossing {G : Type u} [Group G] {r : ℕ} (ω : ℂ)
    (u : Fin r → G) (F : G → ℂ) (t : G) : ℂ :=
  ∑ j, ω ^ j.val * star (F (u j * t))

/-- The short-list ranges, including the two corrections when the length is fourteen.
The size of the support in the outside result counts each root only once. -/
theorem splitting_ranges :
  ∀ k p : ℕ, 1 < k → Odd k → p = k.minFac → LamLeung k p →
    (∀ q v : ℕ, NextFactor k p q → NextFactor k q v →
      (p = 3 → 14 ≤ p * (q - 1) + v - q) ∧
      (p = 5 → 34 ≤ p * (q - 1) + v - q)) ∧
    ∀ X : Multiset ℂ, (∀ z ∈ X, z ∈ roots k) → X.sum = 0 →
      (X.card ≤ 4 * p ∨ (7 ≤ p ∧ X.card ≤ 8 * p) ∨
        (p = 3 ∧ X.card ≤ 14 ∧ 2 ≤ X.count 1)) → PrimePartition k X := by
  sorry

/-- The exact normalized trace and its two bounds away from the identity. -/
theorem trace_bounds :
  ∀ (k p : ℕ) [NeZero k], 1 < k → Odd k → p = k.minFac → ∀ z ∈ roots k,
    (∀ d : ℕ, d ∣ k → IsPrimitiveRoot z d →
      normalizedTrace k z = (ArithmeticFunction.moebius d : ℂ) / (Nat.totient d : ℂ)) ∧
    (z ≠ 1 →
      -1 / ((p - 1 : ℕ) : ℝ) ≤ (normalizedTrace k z).re ∧
      (∀ q, NextFactor k p q →
        (normalizedTrace k z).re ≤ 1 / (((p - 1 : ℕ) : ℝ) * ((q - 1 : ℕ) : ℝ))) ∧
      ((¬ ∃ q, NextFactor k p q) → (normalizedTrace k z).re ≤ 0)) := by
  sorry

/-- For equal sums with `X.card < p`, a deficiency in `Y` forces a second prime
divisor of `k` and the indicated lower bound on the length of `Y`. -/
theorem missing_letter :
  ∀ k p : ℕ, 1 < k → Odd k → p = k.minFac → ∀ X Y : Multiset ℂ,
    (∀ z ∈ X, z ∈ roots k) → (∀ z ∈ Y, z ∈ roots k) →
    X.sum = Y.sum → X.card < p → ¬ X ≤ Y →
    ∃ q, NextFactor k p q ∧ (p - X.card) * (q - 1) ≤ Y.card := by
  sorry

/-- The energy identity, first in the given embedding and then in every embedding
of the cyclotomic field. -/
theorem sum_energy :
  ∀ (k : ℕ) (G : Type u) [Group G] [Fintype G], 1 < k → Odd k → 1 < Fintype.card G →
    ∀ A B : G → ℂ, (A, B) ∈ legendrePairs k G →
      let K := Subfield.closure (roots k)
      ‖rowSum A‖ ^ 2 + ‖rowSum B‖ ^ 2 = 2 ∧
      ∃ a b : K, (a : ℂ) = rowSum A ∧ (b : ℂ) = rowSum B ∧
        ∀ σ : K →+* ℂ, ‖σ a‖ ^ 2 + ‖σ b‖ ^ 2 = 2 := by
  sorry

/-- Both sums are roots of unity of order dividing `2k` and admit unique signing
when neither sum is zero. -/
theorem signed_sums :
  ∀ (k : ℕ) (G : Type u) [Group G] [Fintype G], 1 < k → Odd k → 1 < Fintype.card G →
    ∀ A B : G → ℂ, (A, B) ∈ legendrePairs k G → rowSum A ≠ 0 → rowSum B ≠ 0 →
      rowSum A ∈ roots (2 * k) ∧ rowSum B ∈ roots (2 * k) ∧
      UniqueSign k A ∧ UniqueSign k B := by
  sorry

/-- The signed row as a multiset. A positive sum allows removal of a `1` below
the shortage threshold or at every length for a prime power. A negative sum
always allows adjunction of a `1`. -/
theorem signed_lengths :
  ∀ k p : ℕ, 1 < k → Odd k → p = k.minFac →
    ∀ X : Multiset ℂ, (∀ z ∈ X, z ∈ roots k) → 1 < X.card →
      (X.sum = -1 → (1 ::ₘ X).sum = 0 ∧ (1 ::ₘ X).card = X.card + 1) ∧
      (X.sum = 1 → (∀ q, NextFactor k p q → X.card < (p - 1) * (q - 1)) →
        ∃ Y : Multiset ℂ, X = 1 ::ₘ Y ∧ Y.sum = 0 ∧ Y.card = X.card - 1) := by
  sorry

/-- If the corrected list at a nonidentity lag splits into four `r`-cycles, an outside coset on
one two-cycle row forces the same coset or its inverse on the other, modulo the `r`th roots. -/
theorem two_overlaps :
  ∀ (k r : ℕ) (G : Type u) [Group G] [Fintype G],
    1 < k → Odd k → r.Prime → r ∣ k → Fintype.card G = 2 * r - 1 →
    ∀ A B : G → ℂ, IsRow k A → IsRow k B →
    SplitsIntoCycles 2 r (completedRow A) → SplitsIntoCycles 2 r (completedRow B) →
    ∀ t : G, t ≠ 1 → SplitsIntoCycles 4 r (correctedList A B t) →
    ∀ x : G, A x ^ r ≠ 1 →
      outsideOverlap r A t + outsideOverlap r B t = r ∧
      ∃ y : G, (B y ^ r = A x ^ r ∨ B y ^ r = (A x ^ r)⁻¹) ∧
        ∀ z : G, B z ^ r = 1 ∨ B z ^ r = B y ^ r := by
  sorry

/-- A prime quotient records the positions of the two full cycles up to
reflection for equal orientations and translation for opposite orientations.
Here the exponent `-j` is read modulo the prime cycle length. -/
theorem two_time_moments :
  ∀ (r ℓ : ℕ) (G : Type u) [Group G] [Fintype G],
    r.Prime → ℓ.Prime →
    ∀ π : G →* Multiplicative (ZMod ℓ), Function.Surjective π →
    ∀ u v : Fin r → G, ∀ F H : G → ℂ,
      (∀ x, F x = 0 ∨ F x ∈ roots r) → (∀ x, H x = 0 ∨ H x ∈ roots r) →
      rowSum F = -1 → rowSum H = -1 →
      let ρ := fun x => (π x).toAdd
      let ω := Complex.exp (2 * Real.pi * Complex.I / (r : ℂ))
      ((∀ t, cycleCrossing ω u F t + cycleCrossing ω v H t = 0) →
        ∃ c, ∀ j, ρ (u j) + ρ (v j) = c) ∧
      ((∀ t, cycleCrossing ω u F t + star (cycleCrossing ω v H t⁻¹) = 0) →
        ∃ c, ∀ j, ρ (u j) - ρ (v (-j)) = c) := by
  sorry

/-- Two completed cycles per row and four at every corrected lag force
literal descent. The prime need not be the least divisor of the alphabet. -/
theorem two_cycle_descent :
  ∀ (k r : ℕ) (G : Type u) [Group G] [Fintype G],
    1 < k → Odd k → r.Prime → r ∣ k → Fintype.card G = 2 * r - 1 →
    FeitThompson G →
    ∀ A B : G → ℂ, IsRow k A → IsRow k B →
    SplitsIntoCycles 2 r (completedRow A) → SplitsIntoCycles 2 r (completedRow B) →
    (∀ t : G, t ≠ 1 → SplitsIntoCycles 4 r (correctedList A B t)) →
      IsRow r A ∧ IsRow r B := by
  sorry

/-- At order `2p - 1`, normalization and the splittings hold before the
moment argument is used. Neither sum is zero. -/
theorem boundary_splitting :
  ∀ (k p : ℕ) (G : Type u) [Group G] [Fintype G],
    1 < k → Odd k → p = k.minFac → Fintype.card G = 2 * p - 1 →
    ∀ A B : G → ℂ, (A, B) ∈ legendrePairs k G →
      rowSum A ≠ 0 ∧ rowSum B ≠ 0 ∧
      ∃ a b : ℂ, IsUniqueNormalizingPhase k A a ∧ IsUniqueNormalizingPhase k B b ∧
        (phase a A, phase b B) ∈ normalizedPairs k G ∧
        SplitsIntoCycles 2 p (completedRow (phase a A)) ∧
        SplitsIntoCycles 2 p (completedRow (phase b B)) ∧
        ∀ t : G, t ≠ 1 →
          SplitsIntoCycles 4 p (correctedList (phase a A) (phase b B) t) := by
  sorry

end ConductorDescent
