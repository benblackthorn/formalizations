module

public import ConductorDescent.Statements.Pairs
public import Mathlib.Algebra.Group.TypeTags.Finite
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-!
# Independent phases at order five

We write the additive group `ZMod 5` multiplicatively only to use the same
autocorrelation as for arbitrary groups. The product of two sites adds their indices.
-/

public section

namespace ConductorDescent

/-- The entries indexed by `0, 1, 2, 3, 4` are the indicated powers of `ω`. -/
@[expose]
noncomputable def fiveRow (ω : ℂ) (e : Fin 5 → ℕ) : Multiplicative (ZMod 5) → ℂ :=
  fun x => ω ^ e x.toAdd

/-- The number of ratios equal to `z` at right lag `t`, counting both rows. -/
@[expose]
noncomputable def pooledRatioCount {G : Type*} [Group G] [Fintype G]
    (A B : G → ℂ) (t : G) (z : ℂ) : ℕ :=
  let count (W : G → ℂ) :=
    (Finset.univ.filter fun x => W (x * t) ≠ 0 ∧ W x / W (x * t) = z).card
  count A + count B

/-- At order five the pooled counts are `2, 4, 4` at each nonzero lag.
Independent phases give a fifteenth-root pair with no cube-root entries. -/
@[expose]
def OrderFiveExample : Prop :=
  ∀ ξ : ℂ, IsPrimitiveRoot ξ 15 →
    let ω := ξ ^ 5
    let A := fiveRow ω ![0, 1, 2, 2, 1]
    let B := fiveRow ω ![0, 2, 1, 1, 2]
    let A' := phase ξ A
    let B' := phase (ξ ^ 2) B
    (A, B) ∈ normalizedPairs 3 (Multiplicative (ZMod 5)) ∧
      (∀ t : Multiplicative (ZMod 5), t ≠ 1 →
        pooledRatioCount A B t 1 = 2 ∧ pooledRatioCount A B t ω = 4 ∧
        pooledRatioCount A B t (ω ^ 2) = 4) ∧
      (A', B') ∈ legendrePairs 15 (Multiplicative (ZMod 5)) ∧
      (∀ x, A' x ∉ roots 3 ∧ B' x ∉ roots 3) ∧
      IsUniqueNormalizingPhase 15 A' ξ⁻¹ ∧ IsUniqueNormalizingPhase 15 B' (ξ ^ 2)⁻¹

end ConductorDescent
