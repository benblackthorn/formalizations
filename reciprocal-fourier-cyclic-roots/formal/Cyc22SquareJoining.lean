module

public import Cyc22SquareArithmetic
public import Cyc22SquareForced
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

theorem charge_ordered {p : Masks} (hm : p.1.card ≤ p.2.card) :
    charge p = bothExcess p := by
  have hu := majority_doubles p.1
  have hv := majority_doubles p.2
  change max (majority p.1 + doubles p.2 - p.2.card) (doubles p.1 + majority p.2 - p.2.card) =
    (majority p.1 + doubles p.2 - max p.1.card p.2.card) +
    (majority p.2 + doubles p.1 - max p.2.card p.1.card)
  omega

theorem both_swap (p : Masks) : bothExcess p.swap = bothExcess p := by
  change inputExcess p.swap + inputExcess p = inputExcess p + inputExcess p.swap
  exact Nat.add_comm _ _

theorem deficit_swap (q : C22ProjectiveRoot) (p : Masks) :
    c22LiteralResidualSignedDeficit q p.swap = c22LiteralResidualSignedDeficit q p := by
  obtain ⟨U,V⟩ := p
  change c22LiteralResidualSignedDeficit q (V,U) = _
  simp only [c22LiteralResidualSignedDeficit,Nat.add_comm V.card U.card,
    min_comm V.card U.card,c22OrderedFourierMinor_rank_swap q U V]

/-- Sort on cardinality alone; a square remains in its original order. -/
@[expose] def flexible (q : C22ProjectiveRoot) (p : Masks) : ℤ :=
  if p.1.card ≤ p.2.card then trimmed q p else trimmed q p.swap

/-- Alternating sum of flexible contributions over ordered mask pairs. -/
@[expose] def flexibleSum (q : C22ProjectiveRoot) : ℤ :=
  ∑ p : Masks, signedUnit p * flexible q p

private theorem split_sorted (q : C22ProjectiveRoot) {p : Masks}
    (hm : p.1.card ≤ p.2.card) :
    c22LiteralResidualSignedDeficit q p =
      signedUnit p * (bothExcess p : ℤ) + signedUnit p * trimmed q p := by
  rw [native_split q hm,charge_ordered hm,mul_add,signedUnit]

theorem split_ordered (q : C22ProjectiveRoot) (p : Masks) :
    c22LiteralResidualSignedDeficit q p =
      signedUnit p * (bothExcess p : ℤ) + signedUnit p * flexible q p := by
  by_cases h : p.1.card ≤ p.2.card
  · rw [flexible,ite_eq_left h]
    exact split_sorted q h
  · have hs : p.swap.1.card ≤ p.swap.2.card := le_of_not_ge h
    rw [flexible,ite_eq_right h,← deficit_swap q p,split_sorted q hs,unit_swap,both_swap]

/-- The exact native labelled signed sum, reduced by the proved
contribution of all forced masks. -/
theorem native_forced_split (q : C22ProjectiveRoot) :
    c22LiteralResidualSignedSum q = 42833126336 + flexibleSum q := by
  unfold c22LiteralResidualSignedSum flexibleSum
  simp only [split_ordered,Finset.sum_add_distrib,forced_signed_total]

theorem negative_euler_iff_flexible (q : C22ProjectiveRoot) :
    -(c22PhysicalProjectiveDecone q).projectiveRankEuler = (495308262856 : ℤ) ↔
      flexibleSum q = 116485248 := by
  rw [c22Physical_negProjectiveRankEuler_eq_betaNumeral_iff_residualNumeral,
    native_forced_split]
  omega

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
