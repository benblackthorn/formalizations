module

public import ConductorDescent.Statements.Boundary
public import ConductorDescent.Statements.Cycles
public import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# The two-cycle argument

The local overlap assertion requires a splitting at just one lag. The time-moment
calculation starts from cancellation of the crossing products in one orientation.
Only the descent lemma uses the odd-order theorem.
-/

public section

namespace ConductorDescent

universe u

/-- The self-overlap at right lag `t` of the sites outside the base coset. -/
@[expose]
noncomputable def outsideOverlap {G : Type u} [Group G] [Fintype G]
    (r : ℕ) (W : G → ℂ) (t : G) : ℕ :=
  (Finset.univ.filter fun x => W x ^ r ≠ 1 ∧ W (x * t) ^ r ≠ 1).card

/-- If the corrected list at a nonidentity lag splits into four `r`-cycles, an outside coset on
one two-cycle row forces the same coset or its inverse on the other, modulo the `r`th roots. -/
@[expose]
def TwoOverlaps : Prop :=
  ∀ (k r : ℕ) (G : Type u) [Group G] [Fintype G],
    1 < k → Odd k → r.Prime → r ∣ k → Fintype.card G = 2 * r - 1 →
    ∀ A B : G → ℂ, IsRow k A → IsRow k B →
    SplitsIntoCycles 2 r (completedRow A) → SplitsIntoCycles 2 r (completedRow B) →
    ∀ t : G, t ≠ 1 → SplitsIntoCycles 4 r (correctedList A B t) →
    ∀ x : G, A x ^ r ≠ 1 →
      outsideOverlap r A t + outsideOverlap r B t = r ∧
      ∃ y : G, (B y ^ r = A x ^ r ∨ B y ^ r = (A x ^ r)⁻¹) ∧
        ∀ z : G, B z ^ r = 1 ∨ B z ^ r = B y ^ r

/-- Crossing products from a full cycle to the other block. At site `u j`
the cycle contributes the `j`th power of the chosen root. -/
@[expose]
noncomputable def cycleCrossing {G : Type u} [Group G] {r : ℕ} (ω : ℂ)
    (u : Fin r → G) (F : G → ℂ) (t : G) : ℂ :=
  ∑ j, ω ^ j.val * star (F (u j * t))

/-- A prime quotient records the positions of the two full cycles up to
reflection for equal orientations and translation for opposite orientations.
Here the exponent `-j` is read modulo the prime cycle length. -/
@[expose]
def TwoTimeMoments : Prop :=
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
        ∃ c, ∀ j, ρ (u j) - ρ (v (-j)) = c)

/-- Two completed cycles per row and four at every corrected lag force
literal descent. The prime need not be the least divisor of the alphabet. -/
@[expose]
def TwoCycleDescent : Prop :=
  ∀ (k r : ℕ) (G : Type u) [Group G] [Fintype G],
    1 < k → Odd k → r.Prime → r ∣ k → Fintype.card G = 2 * r - 1 →
    FeitThompson G →
    ∀ A B : G → ℂ, IsRow k A → IsRow k B →
    SplitsIntoCycles 2 r (completedRow A) → SplitsIntoCycles 2 r (completedRow B) →
    (∀ t : G, t ≠ 1 → SplitsIntoCycles 4 r (correctedList A B t)) →
      IsRow r A ∧ IsRow r B

/-- At order `2p - 1`, normalization and the splittings hold before the
moment argument is used. Neither sum is zero. -/
@[expose]
def BoundarySplitting : Prop :=
  ∀ (k p : ℕ) (G : Type u) [Group G] [Fintype G],
    1 < k → Odd k → p = k.minFac → Fintype.card G = 2 * p - 1 →
    ∀ A B : G → ℂ, (A, B) ∈ legendrePairs k G →
      rowSum A ≠ 0 ∧ rowSum B ≠ 0 ∧
      ∃ a b : ℂ, IsUniqueNormalizingPhase k A a ∧ IsUniqueNormalizingPhase k B b ∧
        (phase a A, phase b B) ∈ normalizedPairs k G ∧
        SplitsIntoCycles 2 p (completedRow (phase a A)) ∧
        SplitsIntoCycles 2 p (completedRow (phase b B)) ∧
        ∀ t : G, t ≠ 1 →
          SplitsIntoCycles 4 p (correctedList (phase a A) (phase b B) t)

end ConductorDescent
