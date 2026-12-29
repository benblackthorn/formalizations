module

public import BHT1TensorStatement
import BHT1TensorGenerators
import BHT1TensorReadback
import BHT1VelocityProjection

public section

namespace BHT1TensorStatement.Solution

open Butson.TensorScale
open Butson.SheetMeasure.Physical (Balanced)

/-- The inner subgroup is read after identifying the outer one.
    In particular this is an equality of index carriers, not of two counts. -/
private theorem same_at {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
    {k : ℕ} [NeZero k] {ξ : ℂ} (H : Matrix I I ℂ)
    (hz : IsPrimitiveRoot ξ k) (ht : ∀ i j, H i j ^ k = 1) (h : Balanced H) :
    atGroup k H (joint k H) ↔
      let A := Literal.action H hz ht h
      let C := Literal.cyclic H hz ht h
      let c := Curve.dimension (Set.range (A.comp C.subtype))
      let g := Curve.dimension (Set.range A)
      Literal.Conclusions C (Literal.pair H) c g ∧
        ((Set.range fun x => (A x).det).Finite → Literal.Conclusions C H c g) := by
  rw [same_joint H hz ht h]
  unfold atGroup
  rw [same_cyclic H hz ht h]
  simp only [read, same_conclusions]; exact Iff.rfl

theorem printed_claim
    (J : Type) [Fintype J] [DecidableEq J] (k : ℕ) (H : Matrix J J ℂ)
    (hk : 0 < k) (hn : 2 ≤ Fintype.card J) (ht : ∀ i j, H i j ^ k = 1)
    (gram : H * H.conjTranspose = (Fintype.card J : ℂ) • (1 : Matrix J J ℂ)) :
    atGroup k H (joint k H) := by
  let : Nonempty J := Fintype.card_pos_iff.mp (lt_of_lt_of_le (Nat.zero_lt_succ 1) hn)
  let : NeZero k := ⟨hk.ne'⟩
  let hz := Complex.isPrimitiveRoot_exp k hk.ne'
  let h := Literal.balance_of_bh H hk hn ht gram
  exact (same_at H hz ht h).mpr (Literal.velocity_index_from_rates J k H hk hn ht gram)

theorem answer : claim := by
  intro J f d k H hk hn ht gram
  exact printed_claim J k H hk hn ht gram

end BHT1TensorStatement.Solution
