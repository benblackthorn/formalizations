module

public import Cyc22EraseLiveThreeNosign

public section

/- Narrow the row test using just four ordinary weighted sums.
   All tests refer to the original exclusive row set, not an orbit count. -/
open Legendre.Kary.Signed.C22PrimeNewton renaming F → Axis

noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.LiveThree.Mix
open scoped BigOperators Classical
open Moment Lifts

/-- Quadratic weight equal to a residue times its reflection about one half. -/
@[expose] def chargeKey (x : Axis) := x*(1-x)
/-- Power sum against the quadratic residue weight. -/
@[expose] def sample (M : Finset Axis) (i : ℕ) := ∑ x ∈ M, chargeKey x * x^i
/-- Two by two moment determinant at orders zero, one and two. -/
@[expose] def variance (M : Finset Axis) := sample M 0 * sample M 2 - sample M 1^2
/-- Mixed moment determinant involving the third power sum. -/
@[expose] def tiltKey (M : Finset Axis) := sample M 0 * sample M 3 - sample M 1 * sample M 2

theorem kernel (x y : Axis) :
    scale0 (L x y) (H x y) = -(chargeKey x * chargeKey y * (x-y)^2) := by
  simp only [scale0,L,H,Moment.delta,chargeKey]
  ring

/-- Double sum of weighted powers at pairs of residues. -/
@[expose] def samplePair (M : Finset Axis) (i j : ℕ) :=
  ∑ x ∈ M, ∑ y ∈ M, (chargeKey x*x^i)*(chargeKey y*y^j)

theorem pair_read (M : Finset Axis) (i j : ℕ) : samplePair M i j = sample M i * sample M j := by
  simp only [samplePair,sample,← Finset.mul_sum,← Finset.sum_mul]

theorem row_read (M : Finset Axis) :
    leading M = -2 * variance M ∧ drift M = -2 * tiltKey M := by
  constructor
  · calc
      _ = samplePair M 1 1 + samplePair M 1 1 - samplePair M 0 2 - samplePair M 2 0 := by
        simp only [leading,bill,samplePair,← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro x _
        apply Finset.sum_congr rfl
        intro y _
        rw [kernel]
        ring
      _ = _ := by simp only [pair_read,variance]; ring
  calc
    _ = samplePair M 1 2 + samplePair M 2 1 - samplePair M 0 3 - samplePair M 3 0 := by
      simp only [drift,bill,samplePair,← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro x _
      apply Finset.sum_congr rfl
      intro y _
      rw [kernel]
      ring
    _ = _ := by simp only [pair_read,tiltKey]; ring

/-- Symmetric four-key alternative in the zero-tilt classification. -/
@[expose] def symmetric : Finset Axis := {2,5,7,10}

/-- Zero-variance implication distinguishing zero tilt from the remaining alternatives. -/
@[expose] def NarrowRow (M : Finset Axis) : Prop :=
  variance M = 0 →
    (tiltKey M = 0 ∧ (M = Half.plus ∨ M = Half.minus ∨ M = symmetric)) ∨
    (tiltKey M ≠ 0 ∧ Out M)

/-- Local decision procedure for the zero-variance row classification. -/
@[expose, instance_reducible] def rowDecide (M : Finset Axis) : Decidable (NarrowRow M) := by
  unfold NarrowRow Out
  infer_instance
attribute [local instance] rowDecide

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.LiveThree.Mix
end
