module

public import Mathlib.GroupTheory.Solvable
public import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Rows made of two cycles
-/

public section

namespace ConductorDescent

universe u

variable {G : Type u}

/-- The alphabet `μₖ` of complex `k`th roots of unity. -/
@[expose]
def roots (k : ℕ) : Set ℂ := {z | z ^ k = 1}

end ConductorDescent

namespace ConductorDescent

universe u

/-- The odd-order theorem of Feit and Thompson specialized to the given finite group. -/
@[expose]
def FeitThompson (G : Type u) [Group G] [Fintype G] : Prop :=
  Odd (Fintype.card G) → Group.IsSolvable G

end ConductorDescent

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

/-- A partition into `h` cycles of length `r` uses each occurrence exactly once.
Each cycle has its own phase of modulus one and one copy of each rotated root. -/
@[expose]
def SplitsIntoCycles {ι : Type u} (h r : ℕ) (W : ι → ℂ) : Prop :=
  ∃ c : Fin h → ℂ, (∀ i, ‖c i‖ = 1) ∧
    ∃ e : (Fin h × ↥(roots r)) ≃ ι, ∀ i z, W (e (i, z)) = c i * (z : ℂ)

end ConductorDescent

namespace ConductorDescent

universe u

/-- A time quotient of prime order for a nontrivial group of odd order. -/
theorem prime_time_quotient :
  ∀ (G : Type u) [Group G] [Fintype G], 1 < Fintype.card G → Odd (Fintype.card G) →
    FeitThompson G → ∃ ℓ : ℕ, ℓ.Prime ∧
      ∃ π : G →* Multiplicative (ZMod ℓ), Function.Surjective π := by
  sorry

/-- At every site exactly one of the two blocks contributes a letter. -/
@[expose]
def SeparateBlocks {G : Type u} (r : ℕ) (F U : G → ℂ) : Prop :=
  ∀ x, (F x ∈ roots r ∧ U x = 0) ∨ (F x = 0 ∧ U x ∈ roots r)

/-- Directed products from the second block to the first. -/
@[expose]
noncomputable def blockCrossing {G : Type u} [Group G] [Fintype G]
    (F U : G → ℂ) (t : G) : ℂ := ∑ x, U x * star (F (x * t))

/-- The cancellation at a given lag only needs a splitting at that lag. The
identity case follows from disjointness without a splitting. -/
theorem two_crossings :
  ∀ (G : Type u) [Group G] [Fintype G], ∀ k r : ℕ, 1 < k → Odd k → r.Prime → r ∣ k →
    ∀ (η : ℂ), η ∈ roots k → η ^ r ≠ 1 → ∀ F U L V : G → ℂ,
      SeparateBlocks r F U → SeparateBlocks r L V →
      ∀ (opposite : Bool) (t : G),
        let A := fun x => F x + η * U x
        let B := fun x => L x + (if opposite then η⁻¹ else η) * V x
        (t ≠ 1 → SplitsIntoCycles 4 r (correctedList A B t)) →
          blockCrossing F U t +
            (if opposite then star (blockCrossing L V t⁻¹) else blockCrossing L V t) = 0 := by
  sorry

/-- Counts of sites in the fibres of a time projection. -/
@[expose]
noncomputable def timeCount {G : Type u} [Group G] {ℓ : ℕ}
    (π : G →* Multiplicative (ZMod ℓ)) (S : G → Prop) (j : ZMod ℓ) : ℕ :=
  Nat.card {x : G // S x ∧ (π x).toAdd = j}

/-- Overlap at a right lag. -/
@[expose]
noncomputable def rightCount {G : Type u} [Group G] (S : G → Prop) (t : G) : ℕ :=
  Nat.card {x : G // S x ∧ S (x * t)}

/-- Sum of the overlaps on one fibre of the quotient. -/
@[expose]
noncomputable def projectedOverlap {G : Type u} [Group G] [Fintype G] {ℓ : ℕ}
    (π : G →* Multiplicative (ZMod ℓ)) (S : G → Prop) (b : ZMod ℓ) : ℕ :=
  ∑ t : G with (π t).toAdd = b, rightCount S t

/-- The affine matching of the two projected lists implies equal overlap sums.
Separately, the pooled count forces the sum at a nonzero fibre to be odd. -/
theorem two_counts :
  ∀ (G : Type u) [Group G] [Fintype G] (ℓ r : ℕ) [NeZero ℓ],
    ℓ.Prime → r.Prime → Odd r → Odd (Fintype.card G) →
    ∀ π : G →* Multiplicative (ZMod ℓ), Function.Surjective π →
      ∀ u v : Fin r → G, Function.Injective u → Function.Injective v →
        let ρ := fun x => (π x).toAdd
        let S := fun x => x ∈ Set.range u
        let T := fun x => x ∈ Set.range v
        let f := timeCount π S
        let g := timeCount π T
        (((∃ c, ∀ j, ρ (u j) + ρ (v j) = c) ∨ (∃ c, ∀ j, ρ (u j) - ρ (v (-j)) = c)) →
          ((∃ c, ∀ j, f j = g (j + c)) ∨ (∃ c, ∀ j, f j = g (c - j))) ∧
          ∀ b : ZMod ℓ, b ≠ 0 →
            projectedOverlap π S b = ∑ j, f j * f (j + b) ∧
            projectedOverlap π S b = projectedOverlap π T b) ∧
        ((∀ t : G, t ≠ 1 → rightCount S t + rightCount T t = r) →
          ∀ b : ZMod ℓ, b ≠ 0 →
            projectedOverlap π S b + projectedOverlap π T b = r * Nat.card π.ker ∧
            Odd (r * Nat.card π.ker)) := by
  sorry

end ConductorDescent
