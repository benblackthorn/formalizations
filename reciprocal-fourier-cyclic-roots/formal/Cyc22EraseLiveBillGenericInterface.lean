module

public import Cyc22EraseDegreePairsInterface
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Algebra.BigOperators.GroupWithZero.Finset

public section

/- Generic complex arrangement degree on the original balanced
   time and Fourier weights, not just on one line in that space. -/
noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt
namespace Plane.Interior.Spread.Compare.Audit
open scoped BigOperators Classical
open Cyc22.LengthInterface.Nonresonant
open Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Physical.Displayed.Endpoint

/-- Nonempty proper subsets of the arrangement marks. -/
@[expose] def properCuts : Finset (Finset Mark) :=
  Finset.univ.filter fun H => H.Nonempty ∧ H ≠ Finset.univ

/-- Product of the weight sums over all proper nonempty subsets. -/
@[expose] def discriminant : MvPolynomial Mark ℂ :=
  ∏ H ∈ properCuts, ∑ i ∈ H, MvPolynomial.X i

theorem discr_iff (w : Mark → ℂ) :
    MvPolynomial.eval w discriminant ≠ 0 ↔
      ∀ H : Finset Mark, H.Nonempty → H ≠ Finset.univ → (∑ i ∈ H, w i) ≠ 0 := by
  have ev : MvPolynomial.eval w discriminant = ∏ H ∈ properCuts, ∑ i ∈ H, w i := by
    simp only [discriminant, map_prod, map_sum, MvPolynomial.eval_X]
  rw [ev, Finset.prod_ne_zero_iff]
  constructor
  · intro h H pos proper
    exact h H (Finset.mem_filter.mpr ⟨Finset.mem_univ _, pos, proper⟩)
  intro h H mem
  obtain ⟨_, pos, proper⟩ := Finset.mem_filter.mp mem
  exact h H pos proper

/-- Balanced test weight equal to one away from the distinguished time mark. -/
@[expose] def anchorWeight (i : Mark) : ℂ :=
  1 - (if i = (.inl 0 : Mark) then (Fintype.card Mark : ℂ) else 0)

theorem anchor_sum (H : Finset Mark) :
    (∑ i ∈ H, anchorWeight i) = (H.card : ℂ) -
      (if (.inl 0 : Mark) ∈ H then (Fintype.card Mark : ℂ) else 0) := by
  simp [anchorWeight, Finset.sum_sub_distrib, Finset.sum_ite_eq', nsmul_eq_mul]

theorem anchor_ok :
    (∑ i, anchorWeight i) = 0 ∧ MvPolynomial.eval anchorWeight discriminant ≠ 0 := by
  constructor
  · rw [anchor_sum]
    simp
  apply (discr_iff _).mpr
  intro H pos proper
  rw [anchor_sum]
  by_cases ha : (.inl 0 : Mark) ∈ H
  · rw [ite_eq_left ha]
    have strict : H ⊂ Finset.univ := by
      refine ⟨Finset.subset_univ _, ?_⟩
      intro h
      exact proper (Finset.ext fun i => ⟨fun _ => Finset.mem_univ _, fun hi => h hi⟩)
    have small : H.card < Fintype.card Mark := by
      simpa only [Finset.card_univ] using Finset.card_lt_card strict
    intro e
    have hh : (H.card : ℂ) = (Fintype.card Mark : ℂ) := sub_eq_zero.mp e
    exact (Nat.ne_of_lt small) (Nat.cast_injective hh)
  rw [ite_eq_right ha, sub_zero]
  have hp : H.card ≠ 0 := (Finset.card_pos.mpr pos).ne'
  exact Nat.cast_ne_zero.mpr hp

end Plane.Interior.Spread.Compare.Audit
end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt
end
