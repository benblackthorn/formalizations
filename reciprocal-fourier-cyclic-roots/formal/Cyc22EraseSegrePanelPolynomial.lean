module

public import Cyc22EraseSegrePencilGauge
public import Cyc22EraseSegreFilterParam
public import Mathlib.Data.Finset.Card
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

public section

noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Plane.Interior.Spread
open scoped BigOperators Classical

/-- Positive time charges and the negative frequency charges. -/
@[expose] def total (t : ℂ) (I J : Finset G) : ℂ :=
  (∑ i ∈ I, Pencil.charge t i) + (∑ _j ∈ J, (-1 : ℂ))

/-- Sum of the selected row charges minus the size of the selected column set. -/
@[expose] def chargePolynomial (I J : Finset G) : Param :=
  (∑ i ∈ I, Pencil.charge (Polynomial.X : Param) i) + (∑ _j ∈ J, (-1 : Param))

theorem read_charge (t : ℂ) (I J : Finset G) :
    ev t (chargePolynomial I J) = total t I J := by
  simp only [chargePolynomial,total,Pencil.charge,map_add,map_sum,map_neg,map_one,map_mul,
    show ev t Polynomial.X = t from Polynomial.aeval_X t,(ev t).commutes]

/-- The anchor subtracts 22 exactly once if it occurs. -/
theorem panel_slope {I : Finset G} (pos : I.Nonempty) (prop : I ≠ Finset.univ) :
    (∑ i ∈ I, pivotZero.μ i) ≠ 0 := by
  have ne : I.card ≠ 22 := by
    intro h
    apply prop
    apply Finset.eq_of_subset_of_card_le (Finset.subset_univ I)
    rw [Finset.card_univ,ZMod.card,h]
  change (∑ i ∈ I, ((1 : ℂ) - (if i = 0 then 22 else 0))) ≠ 0
  rw [Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul,mul_one,Finset.sum_ite_eq']
  by_cases h : (0:G) ∈ I
  · rw [ite_eq_left h]
    intro eqn
    have c := sub_eq_zero.mp eqn
    apply ne
    exact_mod_cast c
  · rw [ite_eq_right h,sub_zero]
    exact Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Finset.card_pos.mpr pos))

theorem nonzero_panel {I : Finset G} (pos : I.Nonempty) (prop : I ≠ Finset.univ)
    (J : Finset G) : chargePolynomial I J ≠ 0 := by
  have slope : total 1 I J - total 0 I J = ∑ i ∈ I, pivotZero.μ i := by
    simp only [total,Pencil.charge,one_mul,zero_mul,add_zero,Finset.sum_add_distrib]
    change ((∑ _i ∈ I, (1 : ℂ)) + (∑ i ∈ I, pivotZero.μ i) + (∑ _j ∈ J, (-1 : ℂ))) -
      ((∑ _i ∈ I, (1 : ℂ)) + (∑ _j ∈ J, (-1 : ℂ))) = _
    ring
  intro dead
  apply panel_slope pos prop
  rw [← slope,← read_charge,← read_charge,dead,map_zero,map_zero,sub_self]

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Plane.Interior.Spread
end
